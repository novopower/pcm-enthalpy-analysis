"""Boundary-immobilized Landau Front-Tracking solver (2nd-order in space & time).

Maps the moving liquid domain [0, s(t)] and solid domain [s(t), L_x] onto fixed
unit intervals xi = x / s(t) in [0, 1] and eta = (x - s(t)) / (L_x - s(t)) in [0, 1].
Includes strict domain-bounds validation (0 < s < L_x) and corrector convergence checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable
import numpy as np
from scipy.linalg import solve_banded

from .materials import PCMMaterial


@dataclass
class LandauResult:
    """Output of a two-phase Landau boundary-immobilized front-tracking simulation."""

    x_liquid: np.ndarray
    x_solid: np.ndarray
    T_liquid_final: np.ndarray
    T_solid_final: np.ndarray
    t_hist: np.ndarray
    s_hist: np.ndarray
    T_probe_hist: np.ndarray
    probe_x: float
    max_coupling_residual: float
    n_steps: int

    def evaluate_temperature(self, x_query: np.ndarray) -> np.ndarray:
        """Interpolate final temperature profile onto arbitrary physical coordinates."""
        xq = np.asarray(x_query, dtype=float)
        s_end = float(self.s_hist[-1])
        T_l = np.interp(xq, self.x_liquid, self.T_liquid_final)
        T_s = np.interp(xq, self.x_solid, self.T_solid_final)
        return np.where(xq <= s_end, T_l, T_s)


def _stefan_velocity(
    T_l: np.ndarray,
    T_s: np.ndarray,
    s: float,
    L_x: float,
    dxi: float,
    deta: float,
    m: PCMMaterial,
) -> float:
    """2nd-order 3-point one-sided finite-difference Stefan front velocity ds/dt."""
    dTl_dxi_1 = (3.0 * T_l[-1] - 4.0 * T_l[-2] + T_l[-3]) / (2.0 * dxi)
    dTs_deta_0 = (-3.0 * T_s[0] + 4.0 * T_s[1] - T_s[2]) / (2.0 * deta)
    q_liquid_in = -(m.k_l / s) * dTl_dxi_1
    q_solid_out = -(m.k_s / (L_x - s)) * dTs_deta_0
    return (q_liquid_in - q_solid_out) / m.rho_L


def _build_operator_coeffs(
    n_int: int,
    h: float,
    diff_coeff: float,
    adv_vec: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Tridiagonal coefficients (sub, diag, sup) of L(T) = diff * T'' + adv * T'."""
    inv_h2 = diff_coeff / (h * h)
    inv_2h = 0.5 / h
    sub = inv_h2 - adv_vec * inv_2h
    diag = np.full(n_int, -2.0 * inv_h2, dtype=float)
    sup = inv_h2 + adv_vec * inv_2h
    return sub, diag, sup


def _crank_nicolson_step(
    T_old: np.ndarray,
    T_bc_left_new: float,
    T_bc_right_new: float,
    h: float,
    dt: float,
    diff_old: float,
    adv_old: np.ndarray,
    diff_new: float,
    adv_new: np.ndarray,
) -> np.ndarray:
    """Single Crank-Nicolson step for dT/dt = diff(t)*T'' + adv(t)*T' with Dirichlet BCs."""
    n_int = len(T_old) - 2
    sub_o, diag_o, sup_o = _build_operator_coeffs(n_int, h, diff_old, adv_old)
    sub_n, diag_n, sup_n = _build_operator_coeffs(n_int, h, diff_new, adv_new)

    T_int = T_old[1:-1]
    rhs = (
        T_int
        + 0.5
        * dt
        * (sub_o * T_old[:-2] + diag_o * T_int + sup_o * T_old[2:])
    )
    rhs[0] += 0.5 * dt * sub_n[0] * T_bc_left_new
    rhs[-1] += 0.5 * dt * sup_n[-1] * T_bc_right_new

    ab = np.zeros((3, n_int), dtype=float)
    ab[1, :] = 1.0 - 0.5 * dt * diag_n
    if n_int > 1:
        ab[0, 1:] = -0.5 * dt * sup_n[:-1]
        ab[2, :-1] = -0.5 * dt * sub_n[1:]

    T_new_int = solve_banded((1, 1), ab, rhs)
    T_new = np.empty_like(T_old)
    T_new[0] = T_bc_left_new
    T_new[1:-1] = T_new_int
    T_new[-1] = T_bc_right_new
    return T_new


def _probe_temperature(
    probe_x: float, s: float, L_x: float, xi: np.ndarray, eta: np.ndarray, T_l: np.ndarray, T_s: np.ndarray
) -> float:
    if probe_x <= s:
        return float(np.interp(probe_x / s, xi, T_l))
    return float(np.interp((probe_x - s) / (L_x - s), eta, T_s))


def solve_landau_front_tracking(
    m: PCMMaterial,
    L_x: float,
    N_liquid: int,
    N_solid: int,
    t_start: float,
    t_end: float,
    n_steps: int,
    s_init: float,
    T_liquid_init_fn: Callable[[np.ndarray], np.ndarray],
    T_solid_init_fn: Callable[[np.ndarray], np.ndarray],
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    probe_x: float | None = None,
    coupling_tol: float = 1e-11,
    max_corrector: int = 25,
) -> LandauResult:
    """Solve two-phase Stefan problem using 2nd-order Landau front-tracking.

    Raises RuntimeError if the interface leaves the valid interior (0, L_x) or if
    the fixed-point Crank-Nicolson coupling fails to converge within `max_corrector`.
    """
    if N_liquid < 3 or N_solid < 3:
        raise ValueError("N_liquid and N_solid must both be at least 3.")
    if n_steps < 1 or L_x <= 0.0 or t_end <= t_start or coupling_tol <= 0.0 or max_corrector < 1:
        raise ValueError("Require n_steps >= 1, L_x > 0, t_end > t_start, coupling_tol > 0, max_corrector >= 1.")
    if not (0.0 < s_init < L_x):
        raise ValueError("Initial front position s_init must satisfy 0 < s_init < L_x.")

    xi = np.linspace(0.0, 1.0, N_liquid + 1)
    eta = np.linspace(0.0, 1.0, N_solid + 1)
    dxi = 1.0 / N_liquid
    deta = 1.0 / N_solid
    xi_int = xi[1:-1]
    eta_int = eta[1:-1]

    s = float(s_init)
    T_l = np.array(T_liquid_init_fn(xi * s), dtype=float, copy=True)
    T_s = np.array(T_solid_init_fn(s + eta * (L_x - s)), dtype=float, copy=True)
    T_l[0] = T_left_fn(t_start)
    T_l[-1] = m.T_m
    T_s[0] = m.T_m
    T_s[-1] = T_right_fn(t_start)

    dt = (t_end - t_start) / n_steps
    px = 0.15 * L_x if probe_x is None else probe_x

    t_hist = np.empty(n_steps + 1, dtype=float)
    s_hist = np.empty(n_steps + 1, dtype=float)
    T_probe_hist = np.empty(n_steps + 1, dtype=float)

    t_hist[0] = t_start
    s_hist[0] = s
    T_probe_hist[0] = _probe_temperature(px, s, L_x, xi, eta, T_l, T_s)

    max_coupling_res = 0.0
    margin = 1e-12 * L_x

    for step in range(n_steps):
        t_n = t_start + step * dt
        t_np1 = t_n + dt
        Tl_bc_np1 = T_left_fn(t_np1)
        Tr_bc_np1 = T_right_fn(t_np1)

        sdot_n = _stefan_velocity(T_l, T_s, s, L_x, dxi, deta, m)
        diff_l_n = m.alpha_l / (s * s)
        adv_l_n = xi_int * (sdot_n / s)
        diff_s_n = m.alpha_s / ((L_x - s) ** 2)
        adv_s_n = (1.0 - eta_int) * (sdot_n / (L_x - s))

        s_pred = s + dt * sdot_n
        if not (margin < s_pred < L_x - margin):
            raise RuntimeError(
                f"Landau predictor front exited valid domain (0, L_x) at step {step + 1}: "
                f"s_pred={s_pred:.6g}, L_x={L_x:.6g}. Reduce dt or enlarge L_x."
            )
        sdot_pred = sdot_n
        T_l_new = T_l
        T_s_new = T_s

        converged = False
        rel_diff = float("inf")
        for _ in range(max_corrector):
            diff_l_np1 = m.alpha_l / (s_pred * s_pred)
            adv_l_np1 = xi_int * (sdot_pred / s_pred)
            diff_s_np1 = m.alpha_s / ((L_x - s_pred) ** 2)
            adv_s_np1 = (1.0 - eta_int) * (sdot_pred / (L_x - s_pred))

            T_l_new = _crank_nicolson_step(
                T_l, Tl_bc_np1, m.T_m,
                dxi, dt, diff_l_n, adv_l_n, diff_l_np1, adv_l_np1,
            )
            T_s_new = _crank_nicolson_step(
                T_s, m.T_m, Tr_bc_np1,
                deta, dt, diff_s_n, adv_s_n, diff_s_np1, adv_s_np1,
            )
            sdot_next = _stefan_velocity(T_l_new, T_s_new, s_pred, L_x, dxi, deta, m)
            s_next = s + 0.5 * dt * (sdot_n + sdot_next)
            if not (margin < s_next < L_x - margin):
                raise RuntimeError(
                    f"Landau corrector front exited valid domain (0, L_x) at step {step + 1}: "
                    f"s_next={s_next:.6g}, L_x={L_x:.6g}."
                )
            rel_s = abs(s_next - s_pred) / max(abs(s_next), L_x * 1e-12)
            rel_v = abs(sdot_next - sdot_pred) / max(abs(sdot_next), 1e-12)
            rel_diff = max(rel_s, rel_v)
            s_pred = s_next
            sdot_pred = sdot_next
            if rel_diff <= coupling_tol:
                converged = True
                break

        if not converged:
            raise RuntimeError(
                f"Landau front-tracking coupling failed to converge at step {step + 1} "
                f"(rel_diff={rel_diff:.3e} > tol={coupling_tol:.3e})."
            )

        max_coupling_res = max(max_coupling_res, rel_diff)
        s = s_pred
        T_l = T_l_new
        T_s = T_s_new

        t_hist[step + 1] = t_np1
        s_hist[step + 1] = s
        T_probe_hist[step + 1] = _probe_temperature(px, s, L_x, xi, eta, T_l, T_s)

    return LandauResult(
        x_liquid=xi * s,
        x_solid=s + eta * (L_x - s),
        T_liquid_final=T_l,
        T_solid_final=T_s,
        t_hist=t_hist,
        s_hist=s_hist,
        T_probe_hist=T_probe_hist,
        probe_x=float(px),
        max_coupling_residual=max_coupling_res,
        n_steps=n_steps,
    )
