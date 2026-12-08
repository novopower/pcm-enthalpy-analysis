"""Tests for the exact two-phase Neumann similarity solution (Theorem 2.1)."""

import unittest
import numpy as np

from pcm_analysis.materials import OCTADECANE_PCM, PCMMaterial
from pcm_analysis.stefan_exact import neumann_transcendental, solve_neumann_two_phase


class TestNeumannExact(unittest.TestCase):
    def setUp(self) -> None:
        self.m = OCTADECANE_PCM
        self.T_w = self.m.T_m + 20.0
        self.T_0 = self.m.T_m - 10.0
        self.sol = solve_neumann_two_phase(self.m, self.T_w, self.T_0)

    def test_transcendental_monotonicity_and_root(self) -> None:
        """Verify Theorem 2.1: F(lambda) is strictly decreasing and F(lambda*) = 0."""
        ste_l = self.m.stefan_liquid(self.T_w)
        ste_s = self.m.stefan_solid(self.T_0)
        nu = self.sol.nu

        grid = np.geomspace(1e-3, 5.0, 200)
        vals = np.array([neumann_transcendental(float(l), ste_l, ste_s, nu) for l in grid])
        self.assertTrue(np.all(np.diff(vals) < 0.0), "F(lambda) must be strictly decreasing.")

        res = neumann_transcendental(self.sol.lam, ste_l, ste_s, nu)
        self.assertLess(abs(res), 1e-13)

    def test_extreme_small_superheat_dynamic_bracket(self) -> None:
        """Referee edge case: T_w - T_m = 1e-12 K, T_m - T_0 = 10 K => lam ~ 6.56e-14."""
        sol_tiny = solve_neumann_two_phase(self.m, self.m.T_m + 1e-12, self.m.T_m - 10.0)
        self.assertGreater(sol_tiny.lam, 0.0)
        self.assertLess(sol_tiny.lam, 1e-12)
        res = neumann_transcendental(
            sol_tiny.lam,
            self.m.stefan_liquid(self.m.T_m + 1e-12),
            self.m.stefan_solid(self.m.T_m - 10.0),
            sol_tiny.nu,
        )
        self.assertLess(abs(res), 1e-12)

    def test_one_phase_limit_T0_equals_Tm(self) -> None:
        """Verify Theorem 2.1 also covers Ste_s = 0 (T_0 = T_m)."""
        sol_1p = solve_neumann_two_phase(self.m, self.T_w, self.m.T_m)
        self.assertLess(abs(sol_1p.stefan_jump_residual(100.0)), 1e-10)
        T_solid = sol_1p.temperature(np.array([0.05]), 100.0)[0]
        self.assertAlmostEqual(float(T_solid), self.m.T_m, places=12)

    def test_stefan_jump_condition_machine_precision(self) -> None:
        """Verify exact Stefan jump condition -k_l dT_l/dx + k_s dT_s/dx = rho*L*ds/dt."""
        for t in [1.0, 50.0, 600.0]:
            res = self.sol.stefan_jump_residual(t)
            self.assertLess(abs(res), 1e-10)

    def test_heat_equation_residual_both_phases(self) -> None:
        """Verify dT/dt = alpha * d^2T/dx^2 inside both liquid and solid phases."""
        t = 120.0
        s_t = float(self.sol.interface_position(t))
        dt = 1e-4
        dx = 1e-6

        for x_pt, alpha in [(0.4 * s_t, self.m.alpha_l), (2.0 * s_t, self.m.alpha_s)]:
            dT_dt = (
                float(self.sol.temperature(np.array([x_pt]), t + dt)[0])
                - float(self.sol.temperature(np.array([x_pt]), t - dt)[0])
            ) / (2.0 * dt)
            T_m = float(self.sol.temperature(np.array([x_pt - dx]), t)[0])
            T_0 = float(self.sol.temperature(np.array([x_pt]), t)[0])
            T_p = float(self.sol.temperature(np.array([x_pt + dx]), t)[0])
            d2T_dx2 = (T_p - 2.0 * T_0 + T_m) / (dx * dx)
            self.assertLess(abs(dT_dt - alpha * d2T_dx2) / max(abs(dT_dt), 1e-6), 1e-5)

    def test_extreme_large_stefan_no_cutoff_discontinuity(self) -> None:
        """Adversarial M4 regression: Ste_l = 1e300 has true root ~26.25 without lam=26 jump."""
        m_ext = PCMMaterial(
            name="extreme", rho=1000.0, c_s=1000.0, c_l=1000.0,
            k_s=1.0, k_l=1.0, L=1.0, T_m=300.0,
        )
        # Ste_l = 1000 * 1e297 / 1 = 1e300 -> exp(lam^2) * sqrt(pi) * lam ~ 1e300 -> lam ~ 26.208
        sol_ext = solve_neumann_two_phase(m_ext, 300.0 + 1e297, 300.0)
        self.assertGreater(sol_ext.lam, 26.1)
        res = neumann_transcendental(sol_ext.lam, 1e300, 0.0, sol_ext.nu)
        self.assertLess(abs(res), 1e-10)

    def test_material_positivity_validation(self) -> None:
        """Non-positive thermophysical parameters must raise ValueError."""
        with self.assertRaises(ValueError):
            PCMMaterial("bad", rho=-1.0, c_s=1.0, c_l=1.0, k_s=1.0, k_l=1.0, L=1.0, T_m=300.0)
        with self.assertRaises(ValueError):
            PCMMaterial("bad", rho=1.0, c_s=1.0, c_l=1.0, k_s=1.0, k_l=1.0, L=0.0, T_m=300.0)


if __name__ == "__main__":
    unittest.main()
