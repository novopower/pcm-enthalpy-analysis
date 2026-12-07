"""Apparent Heat Capacity (AHC) solvers (lagged, explicit local-CFL, and conservative secant).

Regularizes the sharp phase transition over [T_m - eps, T_m + eps] using a C^2(R)
compact raised-cosine liquid fraction:
    f_eps(T) = 0                                                      if T <= T_m - eps
             = 0.5 + (T - T_m)/(2*eps) + sin(pi*(T - T_m)/eps)/(2*pi) if |T - T_m| < eps
             = 1                                                      if T >= T_m + eps

Note that f_eps''(T) = -(pi / (2*eps^2)) * sin(pi*(T - T_m)/eps) vanishes at
T = T_m +/- eps, so f_eps in C^2(R), c_app in C^1(R), and H_eps in C^2(R).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable
import math
import numpy as np
from scipy.linalg import solve_banded

from .materials import PCMMaterial


@dataclass
class AHCResult:
    """Output of an Apparent Heat Capacity simulation."""

    x: np.ndarray
    t_hist: np.ndarray
    s_hist: np.ndarray
    T_final: np.ndarray
    f_l_final: np.ndarray
    energy_stored: float  # True dx * sum(H_eps(T_final) - H_eps(T_init)) [J / m^2]
    energy_flux: float  # Cumulative boundary heat flux [J / m^2]
    signed_energy_error: float  # energy_stored - energy_flux [J / m^2]
    rel_energy_error: float  # |energy_stored - energy_flux| / |energy_flux|
    cumulative_defect: float  # Signed sum of local discrete defects [J / m^2]
    abs_cumulative_defect: float  # Sum of |local discrete defects| (prevents cancellation) [J / m^2]
    T_probe_hist: np.ndarray
    probe_x: float
    eps: float
    n_steps: int


def smooth_liquid_fraction(T: np.ndarray, T_m: float, eps: float) -> np.ndarray:
    """Compact C^2(R) raised-cosine liquid fraction on [T_m - eps, T_m + eps]."""
    if eps <= 0.0:
        raise ValueError("Smoothing half-width eps must be strictly positive.")
    u = (np.asarray(T, dtype=float) - T_m) / eps
    mid = 0.5 + 0.5 * u + np.sin(math.pi * u) / (2.0 * math.pi)
    return np.where(u <= -1.0, 0.0, np.where(u >= 1.0, 1.0, mid))


def dsmooth_liquid_fraction_dT(T: np.ndarray, T_m: float, eps: float) -> np.ndarray:
    """Exact derivative df_eps/dT >= 0 in C^1(R) with integral 1 over [T_m - eps, T_m + eps]."""
    if eps <= 0.0:
        raise ValueError("Smoothing half-width eps must be strictly positive.")
    u = (np.asarray(T, dtype=float) - T_m) / eps
    return np.where(np.abs(u) < 1.0, (1.0 + np.cos(math.pi * u)) / (2.0 * eps), 0.0)


def apparent_heat_capacity(T: np.ndarray, m: PCMMaterial, eps: float) -> np.ndarray:
    """Apparent specific heat c_app(T) = c_s + (c_l - c_s) f_eps(T) + L f'_eps(T)."""
    f = smooth_liquid_fraction(T, m.T_m, eps)
    df = dsmooth_liquid_fraction_dT(T, m.T_m, eps)
    return m.c_s + (m.c_l - m.c_s) * f + m.L * df


def smooth_enthalpy(T: np.ndarray, m: PCMMaterial, eps: float) -> np.ndarray:
    """Exact antiderivative H_eps(T) = int_{T_m - eps}^T rho * c_app(tau) d tau [J / m^3]."""
    T_arr = np.asarray(T, dtype=float)
    u = (T_arr - m.T_m) / eps
    int_f_mid = eps * (
        0.5 * (u + 1.0)
        + 0.25 * (u * u - 1.0)
        - (np.cos(math.pi * u) + 1.0) / (2.0 * math.pi * math.pi)
    )
    int_f = np.where(
        u <= -1.0,
        0.0,
        np.where(u >= 1.0, eps + (T_arr - (m.T_m + eps)), int_f_mid),
    )
    f = smooth_liquid_fraction(T_arr, m.T_m, eps)
    return m.rho * (
        m.c_s * (T_arr - (m.T_m - eps))
        + (m.c_l - m.c_s) * int_f
        + m.L * f
    )


def _harmonic_conductivities(T: np.ndarray, m: PCMMaterial, eps: float) -> tuple[np.ndarray, np.ndarray]:
    """Cell thermal conductivities k_i and harmonic interface averages k_{i+1/2}."""
    f = smooth_liquid_fraction(T, m.T_m, eps)
    k = m.k_s + (m.k_l - m.k_s) * f
    k_face = 2.0 * k[:-1] * k[1:] / (k[:-1] + k[1:])
    return k, k_face


def solve_ahc_semi_implicit(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_start: float,
    t_end: float,
    n_steps: int,
    T_init: np.ndarray,
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    eps: float = 0.5,
    probe_x: float | None = None,
) -> AHCResult:
    """Standard single-pass semi-implicit lagged AHC solver (evaluates c_app & k at T^n)."""
    if N < 1 or n_steps < 1 or L_x <= 0.0 or t_end <= t_start or eps <= 0.0:
        raise ValueError("Require N >= 1, n_steps >= 1, L_x > 0, t_end > t_start, eps > 0.")
    if len(T_init) != N:
        raise ValueError(f"len(T_init)={len(T_init)} must equal N={N}.")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    dt = (t_end - t_start) / n_steps

    T = np.array(T_init, dtype=float, copy=True)
    H0 = smooth_enthalpy(T, m, eps)

    probe_idx = int(np.argmin(np.abs(x - (0.15 * L_x if probe_x is None else probe_x))))
    t_hist = np.empty(n_steps + 1, dtype=float)
    s_hist = np.empty(n_steps + 1, dtype=float)
    T_probe_hist = np.empty(n_steps + 1, dtype=float)

    t_hist[0] = t_start
    s_hist[0] = dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps)))
    T_probe_hist[0] = float(T[probe_idx])

    energy_flux = 0.0
    cumulative_defect = 0.0
    abs_cumulative_defect = 0.0
    ab = np.zeros((3, N), dtype=float)

    for step in range(n_steps):
        t_next = t_start + (step + 1) * dt
        T_l = T_left_fn(t_next)
        T_r = T_right_fn(t_next)

        c_app = apparent_heat_capacity(T, m, eps)
        cap = m.rho * c_app * dx / dt
        k_cell, k_face = _harmonic_conductivities(T, m, eps)

        g_left = 2.0 * k_cell[0] / dx
        g_right = 2.0 * k_cell[-1] / dx
        g_int = k_face / dx if N > 1 else np.empty(0, dtype=float)

        ab.fill(0.0)
        diag = cap.copy()
        diag[0] += g_left
        diag[-1] += g_right
        if N > 1:
            diag[:-1] += g_int
            diag[1:] += g_int
            ab[0, 1:] = -g_int
            ab[2, :-1] = -g_int
        ab[1, :] = diag

        rhs = cap * T
        rhs[0] += g_left * T_l
        rhs[-1] += g_right * T_r

        T_new = solve_banded((1, 1), ab, rhs)

        q_l = g_left * (T_l - T_new[0])
        q_r = g_right * (T_new[-1] - T_r)
        energy_flux += dt * (q_l - q_r)

        H_old = smooth_enthalpy(T, m, eps)
        H_new = smooth_enthalpy(T_new, m, eps)
        local_defect = (H_new - H_old) - m.rho * c_app * (T_new - T)
        cumulative_defect += dx * float(np.sum(local_defect))
        abs_cumulative_defect += dx * float(np.sum(np.abs(local_defect)))

        T = T_new
        t_hist[step + 1] = t_next
        s_hist[step + 1] = dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps)))
        T_probe_hist[step + 1] = float(T[probe_idx])

    H_final = smooth_enthalpy(T, m, eps)
    energy_stored = dx * float(np.sum(H_final - H0))
    signed_err = energy_stored - energy_flux
    rel_err = abs(signed_err) / max(abs(energy_flux), 1e-30)
    return AHCResult(
        x=x,
        t_hist=t_hist,
        s_hist=s_hist,
        T_final=T,
        f_l_final=smooth_liquid_fraction(T, m.T_m, eps),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        signed_energy_error=signed_err,
        rel_energy_error=rel_err,
        cumulative_defect=cumulative_defect,
        abs_cumulative_defect=abs_cumulative_defect,
        T_probe_hist=T_probe_hist,
        probe_x=float(x[probe_idx]),
        eps=eps,
        n_steps=n_steps,
    )


def solve_ahc_secant_conservative(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_start: float,
    t_end: float,
    n_steps: int,
    T_init: np.ndarray,
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    eps: float = 0.5,
    newton_tol: float = 1e-12,
    max_iter: int = 80,
    probe_x: float | None = None,
) -> AHCResult:
    """Conservative corrected/secant AHC solver using the exact smooth enthalpy H_eps(T).

    Solves the discrete conservative balance
        (H_eps(T^{n+1}) - H_eps(T^n)) * dx / dt = q_{i-1/2}^{n+1} - q_{i+1/2}^{n+1}
    with face conductivities k(T^n) frozen at the start of the step via damped Newton
    iteration (equivalent to exact secant apparent heat capacity), providing a fair
    matched smooth-constitutive conservative baseline (Tubini et al., 2021;
    Konig-Haagen & Diarce, 2023).
    """
    if N < 1 or n_steps < 1 or L_x <= 0.0 or t_end <= t_start or eps <= 0.0:
        raise ValueError("Require N >= 1, n_steps >= 1, L_x > 0, t_end > t_start, eps > 0.")
    if len(T_init) != N:
        raise ValueError(f"len(T_init)={len(T_init)} must equal N={N}.")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    dt = (t_end - t_start) / n_steps

    T = np.array(T_init, dtype=float, copy=True)
    H0 = smooth_enthalpy(T, m, eps)

    probe_idx = int(np.argmin(np.abs(x - (0.15 * L_x if probe_x is None else probe_x))))
    t_hist = np.empty(n_steps + 1, dtype=float)
    s_hist = np.empty(n_steps + 1, dtype=float)
    T_probe_hist = np.empty(n_steps + 1, dtype=float)

    t_hist[0] = t_start
    s_hist[0] = dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps)))
    T_probe_hist[0] = float(T[probe_idx])

    energy_flux = 0.0
    ab = np.zeros((3, N), dtype=float)

    for step in range(n_steps):
        t_next = t_start + (step + 1) * dt
        T_l = T_left_fn(t_next)
        T_r = T_right_fn(t_next)
        H_old = smooth_enthalpy(T, m, eps)

        # Freeze conductivities at T^n for clean matched linear diffusion operator
        k_cell, k_face = _harmonic_conductivities(T, m, eps)
        g_left = 2.0 * k_cell[0] / dx
        g_right = 2.0 * k_cell[-1] / dx
        g_int = k_face / dx if N > 1 else np.empty(0, dtype=float)

        T_cur = T.copy()
        converged = False
        rel_res = float("inf")

        for _ in range(max_iter):
            H_cur = smooth_enthalpy(T_cur, m, eps)
            q_l = g_left * (T_l - T_cur[0])
            q_r = g_right * (T_cur[-1] - T_r)
            flux_in = np.empty(N, dtype=float)
            if N == 1:
                flux_in[0] = q_l - q_r
            else:
                q_int = -g_int * (T_cur[1:] - T_cur[:-1])
                flux_in[0] = q_l - q_int[0]
                flux_in[1:-1] = q_int[:-1] - q_int[1:]
                flux_in[-1] = q_int[-1] - q_r

            res = (H_cur - H_old) * dx / dt - flux_in
            scale = max(m.rho_L * dx / dt, float(np.max(np.abs(flux_in))), 1.0)
            rel_res = float(np.max(np.abs(res))) / scale
            if rel_res <= newton_tol:
                converged = True
                break

            c_app = apparent_heat_capacity(T_cur, m, eps)
            diag = m.rho * c_app * dx / dt
            diag[0] += g_left
            diag[-1] += g_right
            ab.fill(0.0)
            if N > 1:
                diag[:-1] += g_int
                diag[1:] += g_int
                ab[0, 1:] = -g_int
                ab[2, :-1] = -g_int
            ab[1, :] = diag

            delta = solve_banded((1, 1), ab, -res)
            # Backtracking line search (only accept descent steps)
            res_norm = float(np.linalg.norm(res))
            omega = 1.0
            improved = False
            while omega >= 1e-4:
                T_try = T_cur + omega * delta
                H_try = smooth_enthalpy(T_try, m, eps)
                q_l_t = g_left * (T_l - T_try[0])
                q_r_t = g_right * (T_try[-1] - T_r)
                f_t = np.empty(N, dtype=float)
                if N == 1:
                    f_t[0] = q_l_t - q_r_t
                else:
                    qi_t = -g_int * (T_try[1:] - T_try[:-1])
                    f_t[0] = q_l_t - qi_t[0]
                    f_t[1:-1] = qi_t[:-1] - qi_t[1:]
                    f_t[-1] = qi_t[-1] - q_r_t
                res_try = (H_try - H_old) * dx / dt - f_t
                if float(np.linalg.norm(res_try)) < res_norm:
                    T_cur = T_try
                    improved = True
                    break
                omega *= 0.5
            if not improved:
                break

        if not converged:
            # Final post-update residual check
            H_cur = smooth_enthalpy(T_cur, m, eps)
            q_l = g_left * (T_l - T_cur[0])
            q_r = g_right * (T_cur[-1] - T_r)
            flux_in = np.empty(N, dtype=float)
            if N == 1:
                flux_in[0] = q_l - q_r
            else:
                q_int = -g_int * (T_cur[1:] - T_cur[:-1])
                flux_in[0] = q_l - q_int[0]
                flux_in[1:-1] = q_int[:-1] - q_int[1:]
                flux_in[-1] = q_int[-1] - q_r
            res = (H_cur - H_old) * dx / dt - flux_in
            scale = max(m.rho_L * dx / dt, float(np.max(np.abs(flux_in))), 1.0)
            rel_res = float(np.max(np.abs(res))) / scale
            if rel_res > newton_tol:
                raise RuntimeError(
                    f"Secant conservative AHC failed to converge at step {step + 1} "
                    f"(rel_res={rel_res:.3e} > tol={newton_tol:.3e})."
                )

        q_l = g_left * (T_l - T_cur[0])
        q_r = g_right * (T_cur[-1] - T_r)
        energy_flux += dt * (q_l - q_r)
        T = T_cur
        t_hist[step + 1] = t_next
        s_hist[step + 1] = dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps)))
        T_probe_hist[step + 1] = float(T[probe_idx])

    H_final = smooth_enthalpy(T, m, eps)
    energy_stored = dx * float(np.sum(H_final - H0))
    signed_err = energy_stored - energy_flux
    rel_err = abs(signed_err) / max(abs(energy_flux), 1e-30)
    return AHCResult(
        x=x,
        t_hist=t_hist,
        s_hist=s_hist,
        T_final=T,
        f_l_final=smooth_liquid_fraction(T, m.T_m, eps),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        signed_energy_error=signed_err,
        rel_energy_error=rel_err,
        cumulative_defect=0.0,
        abs_cumulative_defect=0.0,
        T_probe_hist=T_probe_hist,
        probe_x=float(x[probe_idx]),
        eps=eps,
        n_steps=n_steps,
    )


def solve_ahc_explicit(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_start: float,
    t_end: float,
    T_init: np.ndarray,
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    eps: float = 0.5,
    cfl_safety: float = 0.9,
    probe_x: float | None = None,
) -> AHCResult:
    """Explicit Euler AHC solver using exact cell-wise conductance CFL for DMP stability.

    At every step, enforces
        dt <= cfl_safety * min_i (rho * c_app(T_i^n) * dx) / (g_{i-1/2} + g_{i+1/2})
    so every explicit step is a convex combination of neighbor/boundary temperatures
    (strict discrete maximum principle even for variable k(T) and c(T)).
    """
    if N < 1 or L_x <= 0.0 or t_end <= t_start or eps <= 0.0 or not (0.0 < cfl_safety <= 1.0):
        raise ValueError("Require N >= 1, L_x > 0, t_end > t_start, eps > 0, cfl_safety in (0, 1].")
    if len(T_init) != N:
        raise ValueError(f"len(T_init)={len(T_init)} must equal N={N}.")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx

    T = np.array(T_init, dtype=float, copy=True)
    H0 = smooth_enthalpy(T, m, eps)

    probe_idx = int(np.argmin(np.abs(x - (0.15 * L_x if probe_x is None else probe_x))))
    t_list = [t_start]
    s_list = [dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps)))]
    Tp_list = [float(T[probe_idx])]

    energy_flux = 0.0
    cumulative_defect = 0.0
    abs_cumulative_defect = 0.0
    t_cur = t_start
    n_steps = 0
    t_tol = 1e-12 * max(1.0, abs(t_end))

    while t_cur < t_end - t_tol:
        T_l = T_left_fn(t_cur)
        T_r = T_right_fn(t_cur)

        c_app = apparent_heat_capacity(T, m, eps)
        k_cell, k_face = _harmonic_conductivities(T, m, eps)
        g_left = 2.0 * k_cell[0] / dx
        g_right = 2.0 * k_cell[-1] / dx
        g_int = k_face / dx if N > 1 else np.empty(0, dtype=float)

        g_sum = np.zeros(N, dtype=float)
        g_sum[0] += g_left
        g_sum[-1] += g_right
        if N > 1:
            g_sum[:-1] += g_int
            g_sum[1:] += g_int

        dt_local_max = float(np.min((m.rho * c_app * dx) / g_sum))
        dt = min(cfl_safety * dt_local_max, t_end - t_cur)

        q_l = g_left * (T_l - T[0])
        q_r = g_right * (T[-1] - T_r)
        flux_in = np.empty(N, dtype=float)
        if N == 1:
            flux_in[0] = q_l - q_r
        else:
            q_int = -g_int * (T[1:] - T[:-1])
            flux_in[0] = q_l - q_int[0]
            flux_in[1:-1] = q_int[:-1] - q_int[1:]
            flux_in[-1] = q_int[-1] - q_r

        T_new = T + dt * flux_in / (m.rho * c_app * dx)
        energy_flux += dt * (q_l - q_r)

        H_old = smooth_enthalpy(T, m, eps)
        H_new = smooth_enthalpy(T_new, m, eps)
        local_defect = (H_new - H_old) - m.rho * c_app * (T_new - T)
        cumulative_defect += dx * float(np.sum(local_defect))
        abs_cumulative_defect += dx * float(np.sum(np.abs(local_defect)))

        T = T_new
        t_cur += dt
        n_steps += 1
        t_list.append(t_cur)
        s_list.append(dx * float(np.sum(smooth_liquid_fraction(T, m.T_m, eps))))
        Tp_list.append(float(T[probe_idx]))

    H_final = smooth_enthalpy(T, m, eps)
    energy_stored = dx * float(np.sum(H_final - H0))
    signed_err = energy_stored - energy_flux
    rel_err = abs(signed_err) / max(abs(energy_flux), 1e-30)
    return AHCResult(
        x=x,
        t_hist=np.array(t_list),
        s_hist=np.array(s_list),
        T_final=T,
        f_l_final=smooth_liquid_fraction(T, m.T_m, eps),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        signed_energy_error=signed_err,
        rel_energy_error=rel_err,
        cumulative_defect=cumulative_defect,
        abs_cumulative_defect=abs_cumulative_defect,
        T_probe_hist=np.array(Tp_list),
        probe_x=float(x[probe_idx]),
        eps=eps,
        n_steps=n_steps,
    )
