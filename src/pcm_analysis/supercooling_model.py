"""Non-equilibrium supercooling & recalescence model vs. order-preserving equilibrium cooling.

Two critical numerical design choices (revised following peer review):
1. Equilibrium baseline (`simulate_equilibrium_cooling`) uses the **Kirchhoff potential**
   Phi(H) on the exact same order-preserving finite-volume operator proved in Theorems 4.1
   and 5.1(ii), avoiding the non-monotone harmonic-conductivity counterexample.
2. Non-equilibrium solidification (`simulate_non_equilibrium_cooling`) uses an irreversible
   one-sided Fisher-KPP-type reaction-diffusion crystallization operator
       dphi/dt = kappa_kin * (T_m - T)_+ * (1 - phi) * (phi + phi_seed * 1_{T <= T_nuc})
                 + D_phi * 1_{T < T_m} * (d^2 phi / dx^2)_+
   (units: kappa_kin [K^-1 s^-1], D_phi [m^2 s^-1]), where the positive-part truncation
   enforces irreversible solidification while preserving the convex leading-edge front
   speed scaling v ~ 2 * sqrt(D_phi * kappa_kin * (T_m - T)). Both cooling models use
   c_eff = (c_s + c_l) / 2 so total enthalpy H = rho * c_eff * (T - T_m) + rho * L * (1 - phi)
   is strictly linear in T at fixed phi.
"""

from __future__ import annotations

from dataclasses import dataclass
import numpy as np

from .materials import PCMMaterial


@dataclass
class SupercoolingResult:
    """Output of a 1D PCM cooling simulation with convective boundary heat loss."""

    t_hist: np.ndarray
    T_wall_hist: np.ndarray  # Extrapolated cooled wall temperature T(x=0, t) [K]
    T_probe_hist: np.ndarray  # Temperature at fixed physical probe x = probe_x [K]
    T_center_hist: np.ndarray  # Last cell center x = L_x - dx/2 (adiabatic right wall) [K]
    solid_fraction_hist: np.ndarray  # Mean solid fraction in [0, 1]
    probe_x: float  # Fixed physical probe location [m]
    energy_stored: float  # dx * sum(H_final - H_init) [J / m^2]
    energy_flux: float  # Integrated net heat entering domain (< 0 for cooling) [J / m^2]
    rel_energy_error: float


def _kirchhoff_cooling_step(
    H: np.ndarray,
    m: PCMMaterial,
    c_eff: float,
    dx: float,
    h_conv: float,
    T_amb: float,
) -> tuple[np.ndarray, float, np.ndarray, np.ndarray, float]:
    """Order-preserving Kirchhoff-Enthalpy flux divergence for convective Robin cooling.

    Uses the monotone Kirchhoff potential:
        Phi(H) = (k_s / (rho * c_eff)) * H               if H < 0,
                 0                                       if 0 <= H <= rho * L,
                 (k_l / (rho * c_eff)) * (H - rho * L)   if H > rho * L.
    At the cooled left wall x = 0, solves the exact continuous Robin-Kirchhoff interface
    condition q_in = h_conv * (T_amb - T_wall) = 2 * (K(T_wall) - Phi(H_0)) / dx so q_in
    is non-increasing and (2 / dx)-Lipschitz in Phi(H_0) (preserving monotonicity everywhere).
    """
    N = len(H)
    alpha_s = m.k_s / (m.rho * c_eff)
    alpha_l = m.k_l / (m.rho * c_eff)

    phi = np.where(
        H < 0.0,
        alpha_s * H,
        np.where(H > m.rho_L, alpha_l * (H - m.rho_L), 0.0),
    )
    T = np.where(
        H < 0.0,
        m.T_m + H / (m.rho * c_eff),
        np.where(H > m.rho_L, m.T_m + (H - m.rho_L) / (m.rho * c_eff), m.T_m),
    )
    f_l = np.clip(H / m.rho_L, 0.0, 1.0)
    solid_frac = 1.0 - f_l

    # Solve exact piecewise-linear Robin-Kirchhoff boundary equation for T_wall:
    #   h_conv * (T_amb - T_wall) = 2 * (K(T_wall) - phi[0]) / dx
    # Check liquid branch (T_wall >= T_m => K = k_l * (T_wall - T_m)):
    #   h_conv * (T_amb - T_wall) = (2 * k_l / dx) * (T_wall - T_m) - 2 * phi[0] / dx
    T_wall_l = (h_conv * T_amb + (2.0 * m.k_l / dx) * m.T_m + 2.0 * phi[0] / dx) / (
        h_conv + 2.0 * m.k_l / dx
    )
    if T_wall_l >= m.T_m:
        T_wall = float(T_wall_l)
    else:
        T_wall = float(
            (h_conv * T_amb + (2.0 * m.k_s / dx) * m.T_m + 2.0 * phi[0] / dx)
            / (h_conv + 2.0 * m.k_s / dx)
        )
    q_in = h_conv * (T_amb - T_wall)

    div = np.empty(N, dtype=float)
    if N == 1:
        div[0] = q_in / dx
    else:
        q_int = -(phi[1:] - phi[:-1]) / dx
        div[0] = (q_in - q_int[0]) / dx
        div[1:-1] = (q_int[:-1] - q_int[1:]) / dx
        div[-1] = q_int[-1] / dx
    return div, q_in, T, solid_frac, T_wall


def simulate_equilibrium_cooling(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_end: float,
    T_init: float,
    T_amb: float,
    h_conv: float,
    probe_x: float = 0.003,
    cfl_safety: float = 0.4,
) -> SupercoolingResult:
    """Order-preserving Kirchhoff-Enthalpy equilibrium cooling baseline (uses c_eff = (c_s + c_l)/2)."""
    if N < 1 or L_x <= 0.0 or t_end <= 0.0 or h_conv <= 0.0 or not (0.0 < cfl_safety <= 1.0):
        raise ValueError("Require N >= 1, L_x > 0, t_end > 0, h_conv > 0, cfl_safety in (0, 1].")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    c_eff = 0.5 * (m.c_s + m.c_l)
    alpha_max = max(m.k_s, m.k_l) / (m.rho * c_eff)
    c_max = 2.0 if N == 1 else 3.0
    dt_max = (dx * dx) / (c_max * alpha_max)
    n_steps = max(1, int(np.ceil(t_end / (cfl_safety * dt_max))))
    dt = t_end / n_steps

    H_init_val = (
        m.rho * c_eff * (T_init - m.T_m) + m.rho_L
        if T_init >= m.T_m
        else m.rho * c_eff * (T_init - m.T_m)
    )
    H = np.full(N, H_init_val, dtype=float)
    H0 = H.copy()

    x_ext = np.r_[0.0, x]
    sample_every = max(1, n_steps // 1000)
    t_list, Tw_list, Tp_list, Tc_list, phi_list = [], [], [], [], []

    energy_flux = 0.0
    for step in range(n_steps + 1):
        div, q_in, T_cur, phi_cur, T_wall = _kirchhoff_cooling_step(H, m, c_eff, dx, h_conv, T_amb)
        if step % sample_every == 0 or step == n_steps:
            t_list.append(step * dt)
            Tw_list.append(T_wall)
            Tp_list.append(float(np.interp(probe_x, x_ext, np.r_[T_wall, T_cur])))
            Tc_list.append(float(T_cur[-1]))
            phi_list.append(float(np.mean(phi_cur)))
        if step == n_steps:
            break
        H = H + dt * div
        energy_flux += dt * q_in

    energy_stored = dx * float(np.sum(H - H0))
    rel_err = abs(energy_stored - energy_flux) / max(abs(energy_flux), 1e-30)
    return SupercoolingResult(
        t_hist=np.array(t_list),
        T_wall_hist=np.array(Tw_list),
        T_probe_hist=np.array(Tp_list),
        T_center_hist=np.array(Tc_list),
        solid_fraction_hist=np.array(phi_list),
        probe_x=float(probe_x),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        rel_energy_error=rel_err,
    )


def _convective_flux_div_T(
    T: np.ndarray,
    k_cell: np.ndarray,
    dx: float,
    h_conv: float,
    T_amb: float,
) -> tuple[np.ndarray, float, float]:
    """1D FVM conductive divergence with convective Robin BC at x=0 and adiabatic BC at x=L_x."""
    N = len(T)
    g_left = 1.0 / (1.0 / h_conv + dx / (2.0 * k_cell[0]))
    q_in = g_left * (T_amb - T[0])
    # Exact linear wall temperature matching Robin flux q_in = h_conv * (T_amb - T_wall)
    T_wall = float(T_amb - q_in / h_conv)

    div = np.empty(N, dtype=float)
    if N == 1:
        div[0] = q_in / dx
        return div, q_in, T_wall

    k_face = 2.0 * k_cell[:-1] * k_cell[1:] / (k_cell[:-1] + k_cell[1:])
    q_int = -k_face * (T[1:] - T[:-1]) / dx
    div[0] = (q_in - q_int[0]) / dx
    div[1:-1] = (q_int[:-1] - q_int[1:]) / dx
    div[-1] = q_int[-1] / dx
    return div, q_in, T_wall


def simulate_non_equilibrium_cooling(
    m: PCMMaterial,
    L_x: float,
    N: int,
    t_end: float,
    T_init: float,
    T_amb: float,
    h_conv: float,
    T_nuc: float,
    kappa_kin: float = 0.02,  # Kinetic solidification coefficient [K^-1 s^-1]
    D_phi: float = 2.5e-7,  # Crystal-front propagation diffusivity [m^2 s^-1]
    phi_seed: float = 1e-3,  # Nucleation seed amplitude [-]
    probe_x: float = 0.003,  # Fixed physical interior probe [m]
    cfl_safety: float = 0.35,
) -> SupercoolingResult:
    """Conservative 1D non-equilibrium irreversible Fisher-KPP kinetic solidification model."""
    if N < 1 or L_x <= 0.0 or t_end <= 0.0 or h_conv <= 0.0 or not (0.0 < cfl_safety <= 1.0):
        raise ValueError("Require N >= 1, L_x > 0, t_end > 0, h_conv > 0, cfl_safety in (0, 1].")
    dx = L_x / N
    x = (np.arange(N) + 0.5) * dx
    x_ext = np.r_[0.0, x]
    c_eff = 0.5 * (m.c_s + m.c_l)
    alpha_max = max(m.k_s, m.k_l) / (m.rho * c_eff)
    dt_diff = (dx * dx) / (3.0 * max(alpha_max, D_phi))
    dt_kin = 0.04 / max(kappa_kin * max(m.T_m - T_amb, 1.0), 1e-6)
    dt_max = min(dt_diff, dt_kin)
    n_steps = max(1, int(np.ceil(t_end / (cfl_safety * dt_max))))
    dt = t_end / n_steps

    phi = np.zeros(N, dtype=float)
    H = np.full(N, m.rho * c_eff * (T_init - m.T_m) + m.rho_L, dtype=float)
    H0 = H.copy()

    def recover_T(H_vec: np.ndarray, phi_vec: np.ndarray) -> np.ndarray:
        return m.T_m + (H_vec - m.rho_L * (1.0 - phi_vec)) / (m.rho * c_eff)

    sample_every = max(1, n_steps // 1200)
    t_list, Tw_list, Tp_list, Tc_list, phi_list = [], [], [], [], []

    energy_flux = 0.0
    for step in range(n_steps + 1):
        T_cur = recover_T(H, phi)
        k_cell = m.k_l + (m.k_s - m.k_l) * phi
        div, q_in, T_wall = _convective_flux_div_T(T_cur, k_cell, dx, h_conv, T_amb)

        if step % sample_every == 0 or step == n_steps:
            t_list.append(step * dt)
            Tw_list.append(T_wall)
            Tp_list.append(float(np.interp(probe_x, x_ext, np.r_[T_wall, T_cur])))
            Tc_list.append(float(T_cur[-1]))
            phi_list.append(float(np.mean(phi)))
        if step == n_steps:
            break

        # 1. Conservative total enthalpy update
        H = H + dt * div
        energy_flux += dt * q_in

        # 2. Mesh-independent Fisher-KPP crystallization + physical front diffusion
        T_post = recover_T(H, phi)
        undercooling = np.maximum(m.T_m - T_post, 0.0)
        seed_term = np.where(T_post <= T_nuc, phi_seed, 0.0)
        # Active crystallization once undercooled and either seeded locally or reached by front
        react = kappa_kin * undercooling * (1.0 - phi) * (phi + seed_term)

        # Zero-flux Neumann Laplacian of phi (only spreads into undercooled regions)
        lap_phi = np.zeros(N, dtype=float)
        if N > 1:
            flux_phi = (phi[1:] - phi[:-1]) / dx
            lap_phi[0] = flux_phi[0] / dx
            lap_phi[1:-1] = (flux_phi[1:] - flux_phi[:-1]) / dx
            lap_phi[-1] = -flux_phi[-1] / dx
        diff_phi = np.where(undercooling > 0.0, D_phi * np.maximum(lap_phi, 0.0), 0.0)

        dphi_raw = dt * (react + diff_phi)
        # Enthalpy-projection cap: solidification step cannot overshoot equilibrium T_m
        max_dphi_eq = (m.rho * c_eff * undercooling) / m.rho_L
        dphi = np.minimum(np.maximum(dphi_raw, 0.0), np.minimum(1.0 - phi, max_dphi_eq))
        phi = np.clip(phi + dphi, 0.0, 1.0)

    energy_stored = dx * float(np.sum(H - H0))
    rel_err = abs(energy_stored - energy_flux) / max(abs(energy_flux), 1e-30)
    return SupercoolingResult(
        t_hist=np.array(t_list),
        T_wall_hist=np.array(Tw_list),
        T_probe_hist=np.array(Tp_list),
        T_center_hist=np.array(Tc_list),
        solid_fraction_hist=np.array(phi_list),
        probe_x=float(probe_x),
        energy_stored=energy_stored,
        energy_flux=energy_flux,
        rel_energy_error=rel_err,
    )
