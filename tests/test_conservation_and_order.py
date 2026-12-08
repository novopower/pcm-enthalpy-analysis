"""Tests verifying Theorems 4.1 & 4.2, referee edge cases, secant AHC, and Landau guards."""

import unittest
import numpy as np

from pcm_analysis.materials import OCTADECANE_PCM, PCMMaterial
from pcm_analysis.stefan_exact import solve_neumann_two_phase
from pcm_analysis.enthalpy_solver import solve_enthalpy_explicit, solve_enthalpy_implicit
from pcm_analysis.ahc_solver import (
    apparent_heat_capacity,
    smooth_enthalpy,
    solve_ahc_explicit,
    solve_ahc_secant_conservative,
    solve_ahc_semi_implicit,
)
from pcm_analysis.landau_solver import solve_landau_front_tracking


class TestConservationAndOrder(unittest.TestCase):
    def setUp(self) -> None:
        self.m = OCTADECANE_PCM
        self.T_w = self.m.T_m + 20.0
        self.T_0 = self.m.T_m - 10.0
        self.sol = solve_neumann_two_phase(self.m, self.T_w, self.T_0)
        self.L_x = 0.03
        self.t_start = 40.0
        self.t_end = 640.0

    def _bc_right(self, t: float) -> float:
        return float(self.sol.temperature(np.array([self.L_x]), t)[0])

    def test_theorem4_enthalpy_exact_conservation(self) -> None:
        """Theorem 4.1(i): Explicit and converged implicit Kirchhoff-Enthalpy conserve energy."""
        N = 80
        edges = np.linspace(0.0, self.L_x, N + 1)
        H0 = self.sol.cell_averaged_enthalpy(edges, self.t_start)

        res_exp = solve_enthalpy_explicit(
            self.m, self.L_x, N, self.t_start, self.t_end, H0,
            lambda _: self.T_w, self._bc_right,
        )
        res_imp = solve_enthalpy_implicit(
            self.m, self.L_x, N, self.t_start, self.t_end, 100, H0,
            lambda _: self.T_w, self._bc_right,
        )
        self.assertLess(res_exp.rel_energy_error, 1e-12)
        self.assertLess(res_imp.rel_energy_error, 1e-11)
        self.assertLess(res_imp.max_algebraic_residual, 1e-12)

    def test_single_cell_cfl_quarter_and_dmp(self) -> None:
        """Referee edge case: N=1 requires CFL <= 1/4; dt=0.3 violates DMP and must be rejected."""
        unit_m = PCMMaterial("unit", rho=1.0, c_s=1.0, c_l=1.0, k_s=1.0, k_l=1.0, L=1.0, T_m=0.0)
        # Explicitly requesting 1 step with dt=0.3 > 0.25 must raise ValueError
        with self.assertRaises(ValueError):
            solve_enthalpy_explicit(
                unit_m, L_x=1.0, N=1, t_start=0.0, t_end=0.3, H_init=np.array([-11.0]),
                T_left_fn=lambda _: -10.0, T_right_fn=lambda _: -10.0, n_steps=1,
            )
        # Automatic CFL chooses dt <= 0.25 and respects DMP (never overshoots wall temp -10)
        res = solve_enthalpy_explicit(
            unit_m, L_x=1.0, N=1, t_start=0.0, t_end=0.3, H_init=np.array([-11.0]),
            T_left_fn=lambda _: -10.0, T_right_fn=lambda _: -10.0,
        )
        self.assertLessEqual(float(res.T_final[0]), -10.0 + 1e-12)

    def test_explicit_ahc_variable_conductivity_dmp(self) -> None:
        """Referee edge case: 3-cell [1, -1, 1] explicit AHC must preserve DMP <= 1.0."""
        m_var = PCMMaterial("var", rho=1.0, c_s=1.0, c_l=1.0, k_s=10.0, k_l=1.0, L=1.0, T_m=0.0)
        res = solve_ahc_explicit(
            m_var, L_x=3.0, N=3, t_start=0.0, t_end=0.1, T_init=np.array([1.0, -1.0, 1.0]),
            T_left_fn=lambda _: 1.0, T_right_fn=lambda _: 1.0, eps=0.2,
        )
        self.assertLessEqual(float(np.max(res.T_final)), 1.0 + 1e-12)
        self.assertGreaterEqual(float(np.min(res.T_final)), -1.0 - 1e-12)

    def test_implicit_newton_nonconvergence_raises(self) -> None:
        """Referee edge case: crossing phase kink with max_iter=1 MUST raise RuntimeError."""
        H0 = np.array([-0.01 * self.m.rho_L, -0.01 * self.m.rho_L])
        with self.assertRaises(RuntimeError):
            solve_enthalpy_implicit(
                self.m, self.L_x, 2, 0.0, 2000.0, 1, H0,
                lambda _: self.T_w, lambda _: self.T_0,
                newton_tol=1e-12, max_iter=1,
            )

    def test_theorem4_l1_contraction_and_monotonicity(self) -> None:
        """Theorem 4.1(ii): Explicit Kirchhoff-Enthalpy is order-preserving & L1-contractive."""
        N = 60
        edges = np.linspace(0.0, self.L_x, N + 1)
        H0_a = self.sol.cell_averaged_enthalpy(edges, self.t_start)
        rng = np.random.default_rng(42)
        H0_b = H0_a + rng.uniform(0.0, 0.25 * self.m.rho_L, size=N)

        res_a = solve_enthalpy_explicit(
            self.m, self.L_x, N, self.t_start, self.t_end, H0_a,
            lambda _: self.T_w, self._bc_right, cfl_safety=0.95,
        )
        res_b = solve_enthalpy_explicit(
            self.m, self.L_x, N, self.t_start, self.t_end, H0_b,
            lambda _: self.T_w, self._bc_right, cfl_safety=0.95,
        )
        self.assertTrue(np.all(res_b.H_final >= res_a.H_final - 1e-9))
        l1_init = float(np.sum(np.abs(H0_b - H0_a)))
        l1_final = float(np.sum(np.abs(res_b.H_final - res_a.H_final)))
        self.assertLessEqual(l1_final, l1_init * (1.0 + 1e-12))

    def test_theorem4_2_ahc_defect_and_secant_conservative_baseline(self) -> None:
        """Theorem 4.2 defect identity + verification of matched secant conservative AHC."""
        eps = 0.2
        T_pts = np.linspace(self.m.T_m - 2.0, self.m.T_m + 2.0, 41)
        dT = 1e-6
        num_dH = (smooth_enthalpy(T_pts + dT, self.m, eps) - smooth_enthalpy(T_pts - dT, self.m, eps)) / (2.0 * dT)
        exact_dH = self.m.rho * apparent_heat_capacity(T_pts, self.m, eps)
        self.assertLess(float(np.max(np.abs(num_dH - exact_dH))) / float(np.max(exact_dH)), 1e-7)

        N = 48
        x = (np.arange(N) + 0.5) * (self.L_x / N)
        T0 = self.sol.temperature(x, self.t_start)
        res_lag = solve_ahc_semi_implicit(
            self.m, self.L_x, N, self.t_start, self.t_end, 40, T0,
            lambda _: self.T_w, self._bc_right, eps=0.15,
        )
        self.assertLess(
            abs(res_lag.signed_energy_error - res_lag.cumulative_defect)
            / max(abs(res_lag.energy_flux), 1.0),
            1e-11,
        )
        self.assertGreater(res_lag.rel_energy_error, 0.05)

        # Matched smooth-enthalpy secant conservative AHC conserves energy to ~1e-12
        res_sec = solve_ahc_secant_conservative(
            self.m, self.L_x, N, self.t_start, self.t_end, 40, T0,
            lambda _: self.T_w, self._bc_right, eps=0.15,
        )
        self.assertLess(res_sec.rel_energy_error, 1e-11)

    def test_landau_second_order_and_bounds_guard(self) -> None:
        """Verify Landau ~2nd-order fixed-dt spatial convergence AND domain-exit RuntimeError."""
        s0 = float(self.sol.interface_position(self.t_start))
        s_exact_end = float(self.sol.interface_position(self.t_end))
        errs = []
        for n_sub in [16, 32, 64]:
            res = solve_landau_front_tracking(
                self.m, self.L_x, n_sub, n_sub, self.t_start, self.t_end,
                n_steps=400, s_init=s0,
                T_liquid_init_fn=lambda pts: self.sol.temperature(pts, self.t_start),
                T_solid_init_fn=lambda pts: self.sol.temperature(pts, self.t_start),
                T_left_fn=lambda _: self.T_w,
                T_right_fn=self._bc_right,
            )
            errs.append(abs(float(res.s_hist[-1]) - s_exact_end))

        self.assertGreater(np.log2(errs[0] / errs[1]), 1.85)
        self.assertGreater(np.log2(errs[1] / errs[2]), 1.90)

        # Referee edge case: L_x = 5.30 mm with 4 coarse steps causes overshoot and MUST raise
        L_tight = 0.0053
        with self.assertRaises(RuntimeError):
            solve_landau_front_tracking(
                self.m, L_tight, 16, 16, 40.0, 1040.0, n_steps=4, s_init=s0,
                T_liquid_init_fn=lambda pts: self.sol.temperature(pts, 40.0),
                T_solid_init_fn=lambda pts: self.sol.temperature(pts, 40.0),
                T_left_fn=lambda _: self.T_w,
                T_right_fn=lambda t: float(self.sol.temperature(np.array([L_tight]), t)[0]),
            )

    def test_implicit_high_fourier_roundoff_floor(self) -> None:
        """Adversarial M3 regression: Fo = 2e5 converges cleanly without spurious RuntimeError."""
        m_hc = PCMMaterial(
            name="hc", rho=1000.0, c_s=1000.0, c_l=1000.0,
            k_s=100.0, k_l=0.01, L=1.0e5, T_m=300.0,
        )
        N = 50
        T0 = np.full(N, 290.0)
        res = solve_enthalpy_implicit(
            m_hc, 0.05, N, 0.0, 10000.0, 5, T0,
            lambda _: 295.0, lambda _: 290.0,
        )
        self.assertLess(res.rel_energy_error, 1e-11)


if __name__ == "__main__":
    unittest.main()
