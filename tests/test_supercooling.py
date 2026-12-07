"""Tests for order-preserving equilibrium cooling and mesh-converged recalescence."""

import unittest
import numpy as np

from pcm_analysis.materials import SODIUM_ACETATE_TRIHYDRATE
from pcm_analysis.supercooling_model import (
    _kirchhoff_cooling_step,
    simulate_equilibrium_cooling,
    simulate_non_equilibrium_cooling,
)


class TestSupercooling(unittest.TestCase):
    def test_equilibrium_kirchhoff_operator_is_order_preserving(self) -> None:
        """Referee counterexample check: raising a mushy cell's H must NEVER lower any cell's next H."""
        m = SODIUM_ACETATE_TRIHYDRATE
        c_eff = 0.5 * (m.c_s + m.c_l)
        dx = 0.001
        dt = (dx * dx) / (3.5 * max(m.k_s, m.k_l) / (m.rho * c_eff))
        h_conv = 40.0
        T_amb = m.T_m - 38.0

        # Cold cell 0, mushy cell 1, liquid cell 2
        H_a = np.array([-0.2 * m.rho_L, 0.2 * m.rho_L, 1.2 * m.rho_L])
        H_b = np.array([-0.2 * m.rho_L, 0.8 * m.rho_L, 1.2 * m.rho_L])  # Raised mushy cell 1

        div_a, *_ = _kirchhoff_cooling_step(H_a, m, c_eff, dx, h_conv, T_amb)
        div_b, *_ = _kirchhoff_cooling_step(H_b, m, c_eff, dx, h_conv, T_amb)
        H_a_next = H_a + dt * div_a
        H_b_next = H_b + dt * div_b
        self.assertTrue(np.all(H_b_next >= H_a_next - 1e-9))

    def test_recalescence_conservation_and_mesh_convergence(self) -> None:
        """Verify conservation and mesh-converged recalescence rebound at fixed physical locations."""
        m = SODIUM_ACETATE_TRIHYDRATE
        L_x = 0.015
        t_end = 1600.0
        T_init = m.T_m + 10.0  # 68 °C
        T_amb = m.T_m - 38.0   # 20 °C
        h_conv = 40.0
        T_nuc = m.T_m - 15.0   # 43 °C (15 K supercooling)

        eq = simulate_equilibrium_cooling(m, L_x, 40, t_end, T_init, T_amb, h_conv, probe_x=0.003)
        self.assertLess(eq.rel_energy_error, 1e-12)
        # Order-preserving equilibrium cooling must be monotonically non-increasing at every location
        self.assertTrue(np.all(np.diff(eq.T_wall_hist) <= 1e-9))
        self.assertTrue(np.all(np.diff(eq.T_probe_hist) <= 1e-9))
        self.assertTrue(np.all(np.diff(eq.T_center_hist) <= 1e-9))

        rebounds_wall = []
        rebounds_probe = []
        for N in (40, 80, 160):
            neq = simulate_non_equilibrium_cooling(
                m, L_x, N, t_end, T_init, T_amb, h_conv, T_nuc=T_nuc, probe_x=0.003
            )
            self.assertLess(neq.rel_energy_error, 1e-12)
            # Measure first nucleation event minimum and subsequent recalescence peak
            half = len(neq.t_hist) // 2
            iw = int(np.argmin(neq.T_wall_hist[:half]))
            ip = int(np.argmin(neq.T_probe_hist[:half]))
            rebounds_wall.append(float(np.max(neq.T_wall_hist[iw:]) - neq.T_wall_hist[iw]))
            rebounds_probe.append(float(np.max(neq.T_probe_hist[ip:]) - neq.T_probe_hist[ip]))

        # Both wall and fixed interior probe rebounds must remain substantial (>6 K) and converge
        for rw, rp in zip(rebounds_wall, rebounds_probe):
            self.assertGreater(rw, 6.0)
            self.assertGreater(rp, 6.0)
        # Mesh refinement spread between N=80 and N=160 must be small (< 1.5 K)
        self.assertLess(abs(rebounds_wall[2] - rebounds_wall[1]), 1.5)
        self.assertLess(abs(rebounds_probe[2] - rebounds_probe[1]), 1.5)


if __name__ == "__main__":
    unittest.main()
