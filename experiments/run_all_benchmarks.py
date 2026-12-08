"""Reproduce all 4 revised quantitative benchmarks and generate publication-quality figures.

Major-revision improvements addressing peer-review feedback:
  - Exp 1: Adds matched Secant Conservative AHC baseline (same eps & dt) plus fine-dt sensitivity.
  - Exp 2: Uses fixed fine time step (dt = 1.0 s) across all grids up to N = 640, computes both
    front trajectory error and L^2 temperature error, and logs repeated median wall-clock timings.
  - Exp 3: Logs signed residual, absolute cell-wise defect, and Secant Conservative AHC alongside
    Kirchhoff-Enthalpy and Lagged AHC.
  - Exp 4: Uses order-preserving Kirchhoff equilibrium baseline and verifies mesh convergence
    (N = 40, 80, 160) of Fisher-KPP non-equilibrium recalescence at fixed physical coordinates.
"""

from __future__ import annotations

import json
from pathlib import Path
import statistics
import time
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from pcm_analysis.materials import OCTADECANE_PCM, SODIUM_ACETATE_TRIHYDRATE
from pcm_analysis.stefan_exact import solve_neumann_two_phase
from pcm_analysis.enthalpy_solver import solve_enthalpy_explicit, solve_enthalpy_implicit
from pcm_analysis.ahc_solver import solve_ahc_secant_conservative, solve_ahc_semi_implicit
from pcm_analysis.landau_solver import solve_landau_front_tracking
from pcm_analysis.supercooling_model import (
    simulate_equilibrium_cooling,
    simulate_non_equilibrium_cooling,
)


plt.rcParams.update(
    {
        "font.size": 10.0,
        "axes.titlesize": 11.0,
        "axes.labelsize": 10.0,
        "legend.fontsize": 8.4,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
        "figure.dpi": 220,
        "axes.grid": True,
        "grid.alpha": 0.28,
        "lines.linewidth": 1.85,
    }
)


def _median_runtime(fn, repeats: int = 3):
    times = []
    res = None
    for _ in range(repeats):
        t0 = time.perf_counter()
        res = fn()
        times.append(time.perf_counter() - t0)
    return res, float(statistics.median(times))


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    m = OCTADECANE_PCM
    T_w = m.T_m + 20.0  # 48 °C
    T_0 = m.T_m - 10.0  # 18 °C
    sol = solve_neumann_two_phase(m, T_w, T_0)

    L_x = 0.03  # 3 cm PCM slab
    t_start = 40.0
    t_end = 1040.0
    s_start = float(sol.interface_position(t_start))
    s_end = float(sol.interface_position(t_end))

    def bc_left(_: float) -> float:
        return T_w

    def bc_right(t: float) -> float:
        return float(sol.temperature(np.array([L_x]), t)[0])

    summary: dict = {
        "material": m.name,
        "Ste_l": m.stefan_liquid(T_w),
        "Ste_s": m.stefan_solid(T_0),
        "alpha_l": m.alpha_l,
        "alpha_s": m.alpha_s,
        "neumann_lambda": sol.lam,
        "s_start_mm": s_start * 1e3,
        "s_end_mm": s_end * 1e3,
        "stefan_jump_residual": abs(sol.stefan_jump_residual(t_end)),
    }

    # -------------------------------------------------------------------------
    # Experiment 1: Matched Comparison (incl. Secant Conservative AHC) & Staircase
    # -------------------------------------------------------------------------
    N_coarse = 48
    edges_c = np.linspace(0.0, L_x, N_coarse + 1)
    x_c = 0.5 * (edges_c[:-1] + edges_c[1:])
    H0_c = sol.cell_averaged_enthalpy(edges_c, t_start)
    T0_c = sol.temperature(x_c, t_start)
    probe_x = 0.003

    res_enth = solve_enthalpy_explicit(
        m, L_x, N_coarse, t_start, t_end, H0_c, bc_left, bc_right, probe_x=probe_x
    )
    exact_probe_x = res_enth.probe_x
    res_ahc_stress = solve_ahc_semi_implicit(
        m, L_x, N_coarse, t_start, t_end, 80, T0_c, bc_left, bc_right, eps=0.15, probe_x=exact_probe_x
    )
    res_ahc_secant = solve_ahc_secant_conservative(
        m, L_x, N_coarse, t_start, t_end, 80, T0_c, bc_left, bc_right, eps=0.15, probe_x=exact_probe_x
    )
    res_ahc_fine_dt = solve_ahc_semi_implicit(
        m, L_x, N_coarse, t_start, t_end, 2000, T0_c, bc_left, bc_right, eps=0.15, probe_x=exact_probe_x
    )
    res_ahc_wide_fine = solve_ahc_semi_implicit(
        m, L_x, N_coarse, t_start, t_end, 2000, T0_c, bc_left, bc_right, eps=0.50, probe_x=exact_probe_x
    )
    res_landau = solve_landau_front_tracking(
        m, L_x, 24, 24, t_start, t_end, 200, s_start,
        lambda pts: sol.temperature(pts, t_start),
        lambda pts: sol.temperature(pts, t_start),
        bc_left, bc_right, probe_x=exact_probe_x,
    )

    x_fine = np.linspace(0.0, 0.025, 500)
    T_exact_end = sol.temperature(x_fine, t_end)
    t_dense = np.linspace(t_start, t_end, 300)
    s_exact_hist = sol.interface_position(t_dense)
    T_probe_exact = np.array(
        [float(sol.temperature(np.array([exact_probe_x]), float(tt))[0]) for tt in t_dense]
    )

    fig, axes = plt.subplots(1, 3, figsize=(14.2, 4.2))

    ax = axes[0]
    ax.plot(x_fine * 1e3, T_exact_end - 273.15, "k-", lw=2.3, label="Exact Neumann")
    mask = x_c <= 0.025
    ax.plot(x_c[mask] * 1e3, res_enth.T_final[mask] - 273.15, "o-", ms=3.2, color="#1f77b4",
            label=f"Kirchhoff–Enthalpy (N={N_coarse})")
    ax.plot(x_c[mask] * 1e3, res_ahc_stress.T_final[mask] - 273.15, "s--", ms=3.0, color="#d62728",
            label="Lagged AHC (ε=0.15 K, dt=12.5 s)")
    ax.plot(x_c[mask] * 1e3, res_ahc_secant.T_final[mask] - 273.15, "d-.", ms=3.0, color="#9467bd",
            label="Secant AHC (ε=0.15 K, dt=12.5 s)")
    ax.plot(x_fine * 1e3, res_landau.evaluate_temperature(x_fine) - 273.15, ":", lw=2.2, color="#2ca02c",
            label="Landau Front-Tracking (24+24)")
    ax.axhline(m.T_m - 273.15, color="gray", ls="-.", lw=0.9, alpha=0.7)
    ax.set_xlabel("Position x [mm]")
    ax.set_ylabel("Temperature T [°C]")
    ax.set_title("(a) Final Temperature Profile (t = 1040 s)")
    ax.legend(loc="upper right", frameon=True)

    ax = axes[1]
    ax.plot(t_dense, s_exact_hist * 1e3, "k-", lw=2.3, label="Exact Neumann")
    ax.plot(res_enth.t_hist, res_enth.s_hist * 1e3, "-", color="#1f77b4", label="Kirchhoff–Enthalpy")
    ax.plot(res_ahc_stress.t_hist, res_ahc_stress.s_hist * 1e3, "s--", ms=2.8, markevery=5,
            color="#d62728", label="Lagged AHC (coarse-dt stress test)")
    ax.plot(res_ahc_secant.t_hist, res_ahc_secant.s_hist * 1e3, "d-.", ms=2.8, markevery=6,
            color="#9467bd", label="Secant Conservative AHC")
    ax.plot(res_landau.t_hist, res_landau.s_hist * 1e3, ":", lw=2.2, color="#2ca02c",
            label="Landau Front-Tracking")
    ax.set_xlabel("Time t [s]")
    ax.set_ylabel("Melting Front s(t) [mm]")
    ax.set_title("(b) Melting Front Trajectory s(t)")
    ax.legend(loc="lower right", frameon=True)

    ax = axes[2]
    ax.plot(t_dense, T_probe_exact - 273.15, "k-", lw=2.2, label="Exact Neumann")
    ax.plot(res_enth.t_hist, res_enth.T_probe_hist - 273.15, "-", color="#1f77b4",
            label="Kirchhoff–Enthalpy (staircase)")
    ax.plot(res_landau.t_hist, res_landau.T_probe_hist - 273.15, "--", color="#2ca02c",
            label="Landau Front-Tracking")
    ax.axhline(m.T_m - 273.15, color="gray", ls="-.", lw=0.9, alpha=0.7)
    ax.set_xlabel("Time t [s]")
    ax.set_ylabel(f"Temperature at x = {exact_probe_x*1e3:.2f} mm [°C]")
    ax.set_title("(c) Voller Staircase Artifact at Fixed Probe")
    ax.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_neumann_comparison.png", bbox_inches="tight")
    plt.close(fig)

    summary["exp1"] = {
        "enthalpy_front_err_mm": abs(float(res_enth.s_hist[-1]) - s_end) * 1e3,
        "enthalpy_rel_energy_err": res_enth.rel_energy_error,
        "lagged_ahc_stress_front_err_mm": abs(float(res_ahc_stress.s_hist[-1]) - s_end) * 1e3,
        "lagged_ahc_stress_signed_rel_energy_err": res_ahc_stress.signed_energy_error / res_ahc_stress.energy_flux,
        "lagged_ahc_fine_dt_rel_energy_err": res_ahc_fine_dt.rel_energy_error,
        "lagged_ahc_wide_fine_rel_energy_err": res_ahc_wide_fine.rel_energy_error,
        "secant_ahc_front_err_mm": abs(float(res_ahc_secant.s_hist[-1]) - s_end) * 1e3,
        "secant_ahc_rel_energy_err": res_ahc_secant.rel_energy_error,
        "landau_front_err_mm": abs(float(res_landau.s_hist[-1]) - s_end) * 1e3,
    }

    # -------------------------------------------------------------------------
    # Experiment 2: Fixed Fine dt Spatial Convergence (up to N=640) + L2 Temp Error
    # -------------------------------------------------------------------------
    n_steps_fixed = 1000  # Fixed fine dt = 1.0 s across ALL grids (eliminates dt/dx cancellation)
    Ns_fixed = [40, 80, 160, 320, 640]
    enth_s_err, enth_T_err, enth_time = [], [], []
    sec_s_err, sec_T_err, sec_time = [], [], []

    for N in Ns_fixed:
        edges = np.linspace(0.0, L_x, N + 1)
        xc = 0.5 * (edges[:-1] + edges[1:])
        dx = L_x / N
        H0 = sol.cell_averaged_enthalpy(edges, t_start)
        T0 = sol.temperature(xc, t_start)
        T_ex_xc = sol.temperature(xc, t_end)

        re, te = _median_runtime(
            lambda: solve_enthalpy_implicit(m, L_x, N, t_start, t_end, n_steps_fixed, H0, bc_left, bc_right),
            repeats=3,
        )
        enth_time.append(te)
        s_ex_e = sol.interface_position(re.t_hist)
        enth_s_err.append(float(np.max(np.abs(re.s_hist - s_ex_e))) / s_end)
        enth_T_err.append(float(np.sqrt(dx * np.sum((re.T_final - T_ex_xc) ** 2) / L_x)))

        if N <= 320:
            rs, ts = _median_runtime(
                lambda: solve_ahc_secant_conservative(
                    m, L_x, N, t_start, t_end, n_steps_fixed, T0, bc_left, bc_right, eps=0.5
                ),
                repeats=3,
            )
            sec_time.append(ts)
            s_ex_s = sol.interface_position(rs.t_hist)
            sec_s_err.append(float(np.max(np.abs(rs.s_hist - s_ex_s))) / s_end)
            sec_T_err.append(float(np.sqrt(dx * np.sum((rs.T_final - T_ex_xc) ** 2) / L_x)))

    Ns_landau = [12, 24, 48, 96]
    landau_s_err, landau_T_err, landau_time, landau_dof = [], [], [], []
    x_eval_L2 = np.linspace(0.0, L_x, 2001)
    T_ex_eval = sol.temperature(x_eval_L2, t_end)
    for n_sub in Ns_landau:
        rl, tl = _median_runtime(
            lambda: solve_landau_front_tracking(
                m, L_x, n_sub, n_sub, t_start, t_end, n_steps_fixed, s_start,
                lambda pts: sol.temperature(pts, t_start),
                lambda pts: sol.temperature(pts, t_start),
                bc_left, bc_right,
            ),
            repeats=3,
        )
        landau_time.append(tl)
        s_ex_l = sol.interface_position(rl.t_hist)
        landau_s_err.append(float(np.max(np.abs(rl.s_hist - s_ex_l))) / s_end)
        T_num_eval = rl.evaluate_temperature(x_eval_L2)
        trapezoid_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))
        landau_T_err.append(float(np.sqrt(trapezoid_fn((T_num_eval - T_ex_eval) ** 2, x_eval_L2) / L_x)))
        landau_dof.append(2 * n_sub)

    slope_enth_last = float(np.log2(enth_s_err[-2] / enth_s_err[-1]))
    slope_enth_T_last = float(np.log2(enth_T_err[-2] / enth_T_err[-1]))
    slope_landau_last = float(np.log2(landau_s_err[-2] / landau_s_err[-1]))
    slope_landau_T_last = float(np.log2(landau_T_err[-2] / landau_T_err[-1]))

    fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.3))

    ax = axes[0]
    ax.loglog(Ns_fixed, enth_s_err, "o-", color="#1f77b4",
              label=f"Kirchhoff–Enthalpy (last pair: -{slope_enth_last:.2f})")
    ax.loglog(Ns_fixed[:4], sec_s_err, "d-.", color="#9467bd",
              label="Secant AHC (ε = 0.5 K)")
    ax.loglog(landau_dof, landau_s_err, "^-", color="#2ca02c",
              label=f"Landau Front-Tracking (last pair: -{slope_landau_last:.2f})")
    n_ref = np.array([24.0, 640.0])
    ax.loglog(n_ref, 0.035 * (n_ref / 24.0) ** (-1.0), "k:", alpha=0.45, label=r"$\mathcal{O}(N^{-1})$")
    ax.loglog(n_ref, 0.005 * (n_ref / 24.0) ** (-2.0), "k-.", alpha=0.45, label=r"$\mathcal{O}(N^{-2})$")
    ax.set_xlabel("Spatial DOFs N (fixed Δt = 1.0 s)")
    ax.set_ylabel(r"Relative $L^\infty_t$ Front Error")
    ax.set_title("(a) Front Convergence (Fixed Fine Δt)")
    ax.legend(loc="lower left", fontsize=7.8, frameon=True)

    slope_enth_T_fit = float(-np.polyfit(np.log(Ns_fixed), np.log(enth_T_err), 1)[0])
    ax = axes[1]
    ax.loglog(Ns_fixed, enth_T_err, "o-", color="#1f77b4",
              label=f"Kirchhoff–Enthalpy (5-grid fit: -{slope_enth_T_fit:.2f})")
    ax.loglog(Ns_fixed[:4], sec_T_err, "d-.", color="#9467bd",
              label="Secant AHC (ε = 0.5 K)")
    ax.loglog(landau_dof, landau_T_err, "^-", color="#2ca02c",
              label=f"Landau Front-Tracking (last pair: -{slope_landau_T_last:.2f})")
    ax.loglog(n_ref, 0.15 * (n_ref / 24.0) ** (-1.0), "k:", alpha=0.45, label=r"$\mathcal{O}(N^{-1})$")
    ax.loglog(n_ref, 0.02 * (n_ref / 24.0) ** (-2.0), "k-.", alpha=0.45, label=r"$\mathcal{O}(N^{-2})$")
    ax.set_xlabel("Spatial DOFs N (fixed Δt = 1.0 s)")
    ax.set_ylabel(r"Final $L^2_x$ Temperature Error [K]")
    ax.set_title("(b) Temperature $L^2_x$ Convergence")
    ax.legend(loc="lower left", fontsize=7.8, frameon=True)

    ax = axes[2]
    ax.loglog(np.array(enth_time) * 1e3, enth_s_err, "o-", color="#1f77b4", label="Kirchhoff–Enthalpy")
    ax.loglog(np.array(sec_time) * 1e3, sec_s_err, "d-.", color="#9467bd", label="Secant AHC (ε = 0.5 K)")
    ax.loglog(np.array(landau_time) * 1e3, landau_s_err, "^-", color="#2ca02c", label="Landau Front-Tracking")
    ax.set_xlabel("Median Runtime [ms] (3 runs, fixed Δt = 1.0 s)")
    ax.set_ylabel(r"Relative $L^\infty_t$ Front Error")
    ax.set_title("(c) Accuracy vs. Runtime (1D Benchmark)")
    ax.legend(loc="lower left", fontsize=8.0, frameon=True)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_convergence_order.png", bbox_inches="tight")
    plt.close(fig)

    summary["exp2"] = {
        "fixed_dt_s": (t_end - t_start) / n_steps_fixed,
        "Ns_fixed": Ns_fixed,
        "enthalpy_rel_front_errs": enth_s_err,
        "enthalpy_L2_T_errs_K": enth_T_err,
        "enthalpy_median_ms": [t * 1e3 for t in enth_time],
        "enthalpy_last_pair_front_order": slope_enth_last,
        "enthalpy_last_pair_T_order": slope_enth_T_last,
        "secant_ahc_Ns": Ns_fixed[:4],
        "secant_ahc_rel_front_errs": sec_s_err,
        "secant_ahc_L2_T_errs_K": sec_T_err,
        "secant_ahc_median_ms": [t * 1e3 for t in sec_time],
        "landau_dofs": landau_dof,
        "landau_rel_front_errs": landau_s_err,
        "landau_L2_T_errs_K": landau_T_err,
        "landau_median_ms": [t * 1e3 for t in landau_time],
        "landau_last_pair_front_order": slope_landau_last,
        "landau_last_pair_T_order": slope_landau_T_last,
    }

    # -------------------------------------------------------------------------
    # Experiment 3: Discrete Energy Conservation (Signed + Abs Defect + Secant AHC)
    # -------------------------------------------------------------------------
    N_cons = 80
    edges_cons = np.linspace(0.0, L_x, N_cons + 1)
    x_cons = 0.5 * (edges_cons[:-1] + edges_cons[1:])
    H0_cons = sol.cell_averaged_enthalpy(edges_cons, t_start)
    T0_cons = sol.temperature(x_cons, t_start)

    dts = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 40.0]
    eps_list = [0.05, 0.2, 1.0]
    ahc_signed: dict[float, list[float]] = {e: [] for e in eps_list}
    ahc_abs_def: dict[float, list[float]] = {e: [] for e in eps_list}
    enth_cons_curve: list[float] = []
    sec_cons_curve: list[float] = []

    for dt in dts:
        n_steps = max(1, int(round((t_end - t_start) / dt)))
        re = solve_enthalpy_implicit(m, L_x, N_cons, t_start, t_end, n_steps, H0_cons, bc_left, bc_right)
        enth_cons_curve.append(max(re.rel_energy_error, 1e-16))
        rs = solve_ahc_secant_conservative(
            m, L_x, N_cons, t_start, t_end, n_steps, T0_cons, bc_left, bc_right, eps=0.2
        )
        sec_cons_curve.append(max(rs.rel_energy_error, 1e-16))
        for eps in eps_list:
            ra = solve_ahc_semi_implicit(
                m, L_x, N_cons, t_start, t_end, n_steps, T0_cons, bc_left, bc_right, eps=eps
            )
            ahc_signed[eps].append(max(ra.rel_energy_error, 1e-16))
            ahc_abs_def[eps].append(ra.abs_cumulative_defect / max(abs(ra.energy_flux), 1e-30))

    fig, ax = plt.subplots(figsize=(7.8, 4.6))
    colors_eps = ["#d62728", "#ff7f0e", "#8c564b"]
    for eps, col in zip(eps_list, colors_eps):
        ax.loglog(dts, np.array(ahc_signed[eps]) * 100.0, "s-", color=col,
                  label=f"Lagged AHC (ε = {eps:.2f} K) — non-conservative")
    ax.loglog(dts, np.array(sec_cons_curve) * 100.0, "d--", color="#9467bd", lw=2.0,
              label="Secant Conservative AHC (ε = 0.20 K)")
    ax.loglog(dts, np.array(enth_cons_curve) * 100.0, "o-", color="#1f77b4", lw=2.2,
              label="Kirchhoff–Enthalpy (implicit, converged Newton)")
    ax.axhline(1.0, color="gray", ls="--", lw=1.0, alpha=0.65)
    ax.text(5.2, 0.16, "1% energy balance error threshold", color="dimgray", fontsize=8.6)
    ax.set_xlabel("Time Step Δt [s]")
    ax.set_ylabel("Relative Energy Conservation Error [%]")
    ax.set_title("Discrete First-Law Check: Lagged AHC vs. Secant AHC & Kirchhoff–Enthalpy")
    ax.set_ylim(1e-15, 1000.0)
    ax.legend(loc="center right", frameon=True)
    fig.tight_layout()
    fig.savefig(fig_dir / "fig3_energy_conservation.png", bbox_inches="tight")
    plt.close(fig)

    summary["exp3"] = {
        "dts": dts,
        "enthalpy_rel_energy_errs": enth_cons_curve,
        "secant_ahc_020_rel_energy_errs": sec_cons_curve,
        "lagged_ahc_rel_energy_errs": {str(k): v for k, v in ahc_signed.items()},
        "lagged_ahc_abs_defect_ratios": {str(k): v for k, v in ahc_abs_def.items()},
    }

    # -------------------------------------------------------------------------
    # Experiment 4: Order-Preserving Equilibrium vs. Mesh-Converged Recalescence
    # -------------------------------------------------------------------------
    salt = SODIUM_ACETATE_TRIHYDRATE
    T_init_salt = salt.T_m + 10.0  # 68 °C
    T_amb_salt = salt.T_m - 38.0   # 20 °C
    T_nuc_salt = salt.T_m - 15.0   # 43 °C (prescribed 15 K supercooling threshold)
    probe_salt = 0.003             # Fixed physical interior probe x = 3 mm

    eq_cool = simulate_equilibrium_cooling(
        salt, L_x=0.015, N=80, t_end=1800.0, T_init=T_init_salt, T_amb=T_amb_salt,
        h_conv=40.0, probe_x=probe_salt
    )

    neq_mesh_results = {}
    neq_mesh_metrics = {}
    for N_s in (40, 80, 160):
        res_s = simulate_non_equilibrium_cooling(
            salt, L_x=0.015, N=N_s, t_end=1800.0, T_init=T_init_salt, T_amb=T_amb_salt,
            h_conv=40.0, T_nuc=T_nuc_salt, probe_x=probe_salt
        )
        neq_mesh_results[N_s] = res_s
        half = len(res_s.t_hist) // 2
        iw = int(np.argmin(res_s.T_wall_hist[:half]))
        ip = int(np.argmin(res_s.T_probe_hist[:half]))
        neq_mesh_metrics[str(N_s)] = {
            "rel_energy_err": res_s.rel_energy_error,
            "wall_min_C": float(res_s.T_wall_hist[iw] - 273.15),
            "wall_rebound_K": float(np.max(res_s.T_wall_hist[iw:]) - res_s.T_wall_hist[iw]),
            "probe_3mm_min_C": float(res_s.T_probe_hist[ip] - 273.15),
            "probe_3mm_rebound_K": float(np.max(res_s.T_probe_hist[ip:]) - res_s.T_probe_hist[ip]),
        }

    fig, axes = plt.subplots(1, 2, figsize=(11.8, 4.3))
    ax = axes[0]
    ax.plot(eq_cool.t_hist / 60.0, eq_cool.T_wall_hist - 273.15, "--", color="#1f77b4",
            label="Equilibrium Kirchhoff (wall x = 0)")
    ax.plot(eq_cool.t_hist / 60.0, eq_cool.T_probe_hist - 273.15, ":", color="#1f77b4", lw=1.7,
            label="Equilibrium Kirchhoff (probe x = 3 mm)")
    ax.plot(neq_mesh_results[160].t_hist / 60.0, neq_mesh_results[160].T_wall_hist - 273.15,
            "-", color="#d62728", label="Non-Eq. Fisher–KPP (wall x = 0, N=160)")
    ax.plot(neq_mesh_results[160].t_hist / 60.0, neq_mesh_results[160].T_probe_hist - 273.15,
            "-.", color="#ff7f0e", label="Non-Eq. Fisher–KPP (probe x = 3 mm, N=160)")
    ax.axhline(salt.T_m - 273.15, color="black", ls=":", lw=1.0, label=f"$T_m$ = {salt.T_m-273.15:.0f} °C")
    ax.axhline(T_nuc_salt - 273.15, color="purple", ls=":", lw=1.0, label=f"$T_{{nuc}}$ = {T_nuc_salt-273.15:.0f} °C")
    ax.set_xlabel("Cooling Time [min]")
    ax.set_ylabel("Temperature [°C]")
    ax.set_title(r"(a) Equilibrium vs. Non-Equilibrium ($\mathrm{CH_3COONa\cdot 3H_2O}$ params)")
    ax.legend(loc="upper right", fontsize=7.6, frameon=True)

    ax = axes[1]
    styles = {40: ("--", "#ff9896"), 80: ("-.", "#d62728"), 160: ("-", "#7f0000")}
    for N_s, (ls, col) in styles.items():
        r = neq_mesh_results[N_s]
        reb = neq_mesh_metrics[str(N_s)]["probe_3mm_rebound_K"]
        ax.plot(r.t_hist / 60.0, r.T_probe_hist - 273.15, ls, color=col,
                label=f"N = {N_s} (x = 3 mm rebound = +{reb:.2f} K)")
    ax.axhline(salt.T_m - 273.15, color="black", ls=":", lw=1.0)
    ax.axhline(T_nuc_salt - 273.15, color="purple", ls=":", lw=1.0)
    ax.set_xlabel("Cooling Time [min]")
    ax.set_ylabel("Temperature at Fixed Probe x = 3 mm [°C]")
    ax.set_title("(b) Mesh Convergence of Recalescence (N = 40, 80, 160)")
    ax.set_xlim(5.0, 22.0)
    ax.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig4_supercooling_recalescence.png", bbox_inches="tight")
    plt.close(fig)

    summary["exp4"] = {
        "salt_name": salt.name,
        "eq_rel_energy_err": eq_cool.rel_energy_error,
        "non_eq_mesh_convergence": neq_mesh_metrics,
    }

    with (fig_dir / "benchmark_summary.json").open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("All 4 revised benchmarks completed and saved to:", fig_dir)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
