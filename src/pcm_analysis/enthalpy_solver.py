"""Conservative Kirchhoff-transformed Enthalpy Finite-Volume solvers (explicit & implicit).

Under the Kirchhoff transformation
    Phi(H) = alpha_s * H                 if H < 0,
             0                           if 0 <= H <= rho * L,
             alpha_l * (H - rho * L)     if H > rho * L,
the weak two-phase Stefan PDE simplifies to
    dH/dt = d^2 Phi(H) / dx^2,
handling discontinuous thermal conductivity k_s != k_l without interface flux bias
and conserving discrete total energy up to algebraic solver residual.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable
import numpy as np
from scipy.linalg import solve_banded

from .materials import PCMMaterial


@dataclass
class EnthalpyResult:
    """Output of a Kirchhoff-Enthalpy finite-volume simulation."""

    x: np.ndarray  # Cell centers [m]
    t_hist: np.ndarray  # Time history [s]
    s_hist: np.ndarray  # Integral liquid-volume front s(t) = dx * sum(f_l) [m]
    T_final: np.ndarray  # Final cell temperatures [K]
    H_final: np.ndarray  # Final cell volumetric enthalpies [J / m^3]
    f_l_final: np.ndarray  # Final liquid fractions in [0, 1]
    energy_stored: float  # dx * sum(H_final - H_init) [J / m^2]
    energy_flux: float  # Integrated net boundary heat flux [J / m^2]
    rel_energy_error: float  # |energy_stored - energy_flux| / |energy_flux|
    max_algebraic_residual: float  # Max relative Newton residual across steps (0 for explicit)
    T_probe_hist: np.ndarray  # Temperature history at probe cell
    probe_x: float  # Spatial coordinate of probe cell [m]
    n_steps: int


def kirchhoff_from_enthalpy(H: np.ndarray, m: PCMMaterial) -> np.ndarray:
    """Evaluate Phi(H) = K(gamma(H)) [W / m]."""
    return np.where(
        H < 0.0,
        m.alpha_s * H,
        np.where(H > m.rho_L, m.alpha_l * (H - m.rho_L), 0.0),
    )


def dkirchhoff_dH(H: np.ndarray, m: PCMMaterial) -> np.ndarray:
    """Piecewise derivative Phi'(H) in [0, alpha_max] [m^2 / s]."""
    return np.where(
        H < 0.0,
        m.alpha_s,
        np.where(H > m.rho_L, m.alpha_l, 0.0),
    )


def kirchhoff_from_temperature(T: float, m: PCMMaterial) -> float:
    """Evaluate K(T) = int_{T_m}^T k(tau) d tau [W / m]."""
    if T >= m.T_m:
        return m.k_l * (T - m.T_m)
    return m.k_s * (T - m.T_m)


def temperature_from_enthalpy(H: np.ndarray, m: PCMMaterial) -> np.ndarray:
    """Evaluate single-valued inverse relation T = gamma(H) [K]."""
    return np.where(
        H < 0.0,
        m.T_m + H / (m.rho * m.c_s),
        np.where(
            H > m.rho_L,
            m.T_m + (H - m.rho_L) / (m.rho * m.c_l),
            m.T_m,
        ),
    )


def liquid_fraction_from_enthalpy(H: np.ndarray, m: PCMMaterial) -> np.ndarray:
    """Evaluate liquid fraction f_l(H) = clip(H / (rho * L), 0, 1)."""
    return np.clip(H / m.rho_L, 0.0, 1.0)


def _flux_divergence(
    H: np.ndarray,
    m: PCMMaterial,
    dx: float,
    phi_left: float,
    phi_right: float,
) -> tuple[np.ndarray, float, float]:
    """Compute FVM flux divergence -(q_{i+1/2} - q_{i-1/2}) / dx and boundary fluxes."""
    phi = kirchhoff_from_enthalpy(H, m)
    q_left = 2.0 * (phi_left - phi[0]) / dx
    q_right = 2.0 * (phi[-1] - phi_right) / dx

    div = np.empty_like(H)
    if len(H) == 1:
        div[0] = (q_left - q_right) / dx
        return div, q_left, q_right

    q_int = -(phi[1:] - phi[:-1]) / dx
    div[0] = (q_left - q_int[0]) / dx
    div[1:-1] = (q_int[:-1] - q_int[1:]) / dx
    div[-1] = (q_int[-1] - q_right) / dx
    return div, q_left, q_right


def solve_enthalpy_explicit(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_start: float,
    t_end: float,
    H_init: np.ndarray,
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    cfl_safety: float = 0.9,
    probe_x: float | None = None,
    n_steps: int | None = None,
) -> EnthalpyResult:
    """Explicit Euler Kirchhoff-Enthalpy FVM under sharp monotonicity CFL.

    For half-cell Dirichlet boundaries on both ends:
      - N >= 2: diagonal coefficient is 1 - 3 * alpha_max * dt / dx^2 => CFL <= 1/3.
      - N == 1: single cell touches both boundaries => 1 - 4 * alpha_max * dt / dx^2 => CFL <= 1/4.

    If `n_steps` is provided explicitly, verifies the monotonicity CFL condition
    and raises ValueError if violated.
    """
    if N < 1 or L_x <= 0.0 or t_end <= t_start:
        raise ValueError("Require N >= 1, L_x > 0, and t_end > t_start.")
    if len(H_init) != N:
        raise ValueError(f"len(H_init)={len(H_init)} must equal N={N}.")
    if not (0.0 < cfl_safety <= 1.0):
        raise ValueError("cfl_safety must lie in (0, 1].")
    if n_steps is not None and n_steps < 1:
        raise ValueError("n_steps must be positive when specified.")

    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    c_diag_max = 4.0 if N == 1 else 3.0
    dt_max = (dx * dx) / (c_diag_max * m.alpha_max)

    if n_steps is None:
        n_steps = max(1, int(np.ceil((t_end - t_start) / (cfl_safety * dt_max))))
    dt = (t_end - t_start) / n_steps
    if dt > dt_max * (1.0 + 1e-12):
        raise ValueError(
            f"Explicit CFL violated for N={N}: dt={dt:.6g} > dt_max={dt_max:.6g} "
            f"(c_diag_max={c_diag_max})."
        )

    H = np.array(H_init, dtype=float, copy=True)
    H0 = H.copy()

    probe_idx = int(np.argmin(np.abs(x - (0.15 * L_x if probe_x is None else probe_x))))
    t_hist = np.empty(n_steps + 1, dtype=float)
    s_hist = np.empty(n_steps + 1, dtype=float)
    T_probe_hist = np.empty(n_steps + 1, dtype=float)

    t_hist[0] = t_start
    s_hist[0] = dx * float(np.sum(liquid_fraction_from_enthalpy(H, m)))
    T_probe_hist[0] = float(temperature_from_enthalpy(H[probe_idx : probe_idx + 1], m)[0])

    energy_flux = 0.0
    for step in range(n_steps):
        t_n = t_start + step * dt
        phi_l = kirchhoff_from_temperature(T_left_fn(t_n), m)
        phi_r = kirchhoff_from_temperature(T_right_fn(t_n), m)
        div, q_l, q_r = _flux_divergence(H, m, dx, phi_l, phi_r)
        H = H + dt * div
        energy_flux += dt * (q_l - q_r)

        t_hist[step + 1] = t_n + dt
        s_hist[step + 1] = dx * float(np.sum(liquid_fraction_from_enthalpy(H, m)))
        T_probe_hist[step + 1] = float(
            temperature_from_enthalpy(H[probe_idx : probe_idx + 1], m)[0]
        )

    energy_stored = dx * float(np.sum(H - H0))
    rel_err = abs(energy_stored - energy_flux) / max(abs(energy_flux), 1e-30)
    return EnthalpyResult(
        x=x,
        t_hist=t_hist,
        s_hist=s_hist,
        T_final=temperature_from_enthalpy(H, m),
        H_final=H,
        f_l_final=liquid_fraction_from_enthalpy(H, m),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        rel_energy_error=rel_err,
        max_algebraic_residual=0.0,
        T_probe_hist=T_probe_hist,
        probe_x=float(x[probe_idx]),
        n_steps=n_steps,
    )


def solve_enthalpy_implicit(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_start: float,
    t_end: float,
    n_steps: int,
    H_init: np.ndarray,
    T_left_fn: Callable[[float], float],
    T_right_fn: Callable[[float], float],
    newton_tol: float = 1e-12,
    max_iter: int = 50,
    probe_x: float | None = None,
) -> EnthalpyResult:
    """Fully implicit Backward-Euler Kirchhoff-Enthalpy FVM via semismooth Newton.

    Checks algebraic residual after every step and raises RuntimeError if Newton
    fails to converge within `max_iter` iterations.
    """
    if N < 1 or n_steps < 1 or L_x <= 0.0 or t_end <= t_start:
        raise ValueError("Require N >= 1, n_steps >= 1, L_x > 0, and t_end > t_start.")
    if len(H_init) != N:
        raise ValueError(f"len(H_init)={len(H_init)} must equal N={N}.")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    dt = (t_end - t_start) / n_steps
    r = dt / (dx * dx)

    H = np.array(H_init, dtype=float, copy=True)
    H0 = H.copy()

    probe_idx = int(np.argmin(np.abs(x - (0.15 * L_x if probe_x is None else probe_x))))
    t_hist = np.empty(n_steps + 1, dtype=float)
    s_hist = np.empty(n_steps + 1, dtype=float)
    T_probe_hist = np.empty(n_steps + 1, dtype=float)

    t_hist[0] = t_start
    s_hist[0] = dx * float(np.sum(liquid_fraction_from_enthalpy(H, m)))
    T_probe_hist[0] = float(temperature_from_enthalpy(H[probe_idx : probe_idx + 1], m)[0])

    energy_flux = 0.0
    max_alg_res = 0.0
    ab = np.zeros((3, N), dtype=float)

    for step in range(n_steps):
        t_next = t_start + (step + 1) * dt
        phi_l = kirchhoff_from_temperature(T_left_fn(t_next), m)
        phi_r = kirchhoff_from_temperature(T_right_fn(t_next), m)
        H_old = H.copy()
        H_cur = H.copy()

        converged = False
        rel_res = float("inf")
        roundoff_floor = 64.0 * np.finfo(float).eps * max(1.0, r * m.alpha_max)
        for _ in range(max_iter):
            div, _, _ = _flux_divergence(H_cur, m, dx, phi_l, phi_r)
            res = H_cur - H_old - dt * div
            scale = max(float(np.max(np.abs(H_cur))), m.rho_L)
            rel_res = float(np.max(np.abs(res))) / scale
            if rel_res <= newton_tol:
                converged = True
                break

            dphi = dkirchhoff_dH(H_cur, m)
            ab.fill(0.0)
            diag_coeff = np.full(N, 2.0, dtype=float)
            if N == 1:
                diag_coeff[0] = 4.0
            else:
                diag_coeff[0] = 3.0
                diag_coeff[-1] = 3.0
            ab[1, :] = 1.0 + r * diag_coeff * dphi
            if N > 1:
                ab[0, 1:] = -r * dphi[1:]
                ab[2, :-1] = -r * dphi[:-1]

            delta = solve_banded((1, 1), ab, -res)
            step_rel = float(np.max(np.abs(delta))) / scale
            # Backtracking line search for globalization on high-contrast k_s/k_l
            res_norm = float(np.linalg.norm(res))
            res_l1 = float(np.sum(np.abs(res)))
            omega = 1.0
            accepted = False
            best_H = H_cur + delta
            best_l1 = float("inf")
            while omega >= 1e-6:
                H_try = H_cur + omega * delta
                div_t, _, _ = _flux_divergence(H_try, m, dx, phi_l, phi_r)
                res_try = H_try - H_old - dt * div_t
                l1_try = float(np.sum(np.abs(res_try)))
                if l1_try < best_l1:
                    best_l1 = l1_try
                    best_H = H_try
                if float(np.linalg.norm(res_try)) < res_norm or l1_try < res_l1:
                    H_cur = H_try
                    accepted = True
                    break
                omega *= 0.5
            if not accepted:
                H_cur = best_H
            if step_rel <= 1e-14 and rel_res <= max(newton_tol, roundoff_floor):
                converged = True
                break

        if not converged:
            # Final post-update residual check
            div, _, _ = _flux_divergence(H_cur, m, dx, phi_l, phi_r)
            res = H_cur - H_old - dt * div
            scale = max(float(np.max(np.abs(H_cur))), m.rho_L)
            rel_res = float(np.max(np.abs(res))) / scale
            if rel_res > newton_tol:
                raise RuntimeError(
                    f"Implicit Kirchhoff-Enthalpy Newton failed to converge at step {step + 1} "
                    f"(rel_res={rel_res:.3e} > tol={newton_tol:.3e} after max_iter={max_iter})."
                )

        max_alg_res = max(max_alg_res, rel_res)
        H = H_cur
        _, q_l, q_r = _flux_divergence(H, m, dx, phi_l, phi_r)
        energy_flux += dt * (q_l - q_r)

        t_hist[step + 1] = t_next
        s_hist[step + 1] = dx * float(np.sum(liquid_fraction_from_enthalpy(H, m)))
        T_probe_hist[step + 1] = float(
            temperature_from_enthalpy(H[probe_idx : probe_idx + 1], m)[0]
        )

    energy_stored = dx * float(np.sum(H - H0))
    rel_err = abs(energy_stored - energy_flux) / max(abs(energy_flux), 1e-30)
    return EnthalpyResult(
        x=x,
        t_hist=t_hist,
        s_hist=s_hist,
        T_final=temperature_from_enthalpy(H, m),
        H_final=H,
        f_l_final=liquid_fraction_from_enthalpy(H, m),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        rel_energy_error=rel_err,
        max_algebraic_residual=max_alg_res,
        T_probe_hist=T_probe_hist,
        probe_x=float(x[probe_idx]),
        n_steps=n_steps,
    )
