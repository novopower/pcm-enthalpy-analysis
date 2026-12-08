"""Exact analytical two-phase Neumann similarity solution for the 1D Stefan problem."""

from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np
from scipy.optimize import brentq
from scipy.special import erf, erfcx

from .materials import PCMMaterial


def _safe_erfc_ratio(u: np.ndarray | float, v: float) -> np.ndarray | float:
    """Compute erfc(u) / erfc(v) safely without 0/0 underflow for large u, v.

    Uses erfc(u) / erfc(v) = exp(v^2 - u^2) * erfcx(u) / erfcx(v).
    For u >= v >= 0, v^2 - u^2 <= 0 so exp(v^2 - u^2) never overflows.
    """
    u_arr = np.asarray(u, dtype=float)
    diff = v * v - u_arr * u_arr
    # Guard against underflow/overflow in exp(diff)
    ratio = np.where(
        diff < -700.0,
        0.0,
        np.exp(np.clip(diff, -700.0, 700.0)) * erfcx(u_arr) / float(erfcx(v)),
    )
    return float(ratio) if np.ndim(u) == 0 else ratio


def neumann_transcendental(
    lam: float,
    ste_l: float,
    ste_s: float,
    nu: float,
) -> float:
    """Evaluate the two-phase Neumann transcendental residual F(lambda).

    F(lam) = Ste_l / (exp(lam^2) * erf(lam))
           - Ste_s / (nu * exp(nu^2 * lam^2) * erfc(nu * lam))
           - sqrt(pi) * lam

    Guards against overflow in exp(lam^2) for large lam and uses erfcx for the
    solid term.
    """
    if lam <= 0.0:
        raise ValueError("Similarity root lambda must be strictly positive.")
    log_liquid = math.log(ste_l) - lam * lam
    if log_liquid < -745.0:
        term_liquid = 0.0
    elif log_liquid > 709.0:
        term_liquid = float("inf")
    else:
        term_liquid = math.exp(log_liquid) / float(erf(lam))
    term_solid = (
        ste_s / (nu * float(erfcx(nu * lam))) if ste_s > 0.0 else 0.0
    )
    return term_liquid - term_solid - math.sqrt(math.pi) * lam


@dataclass(frozen=True)
class NeumannSolution:
    """Exact two-phase Neumann solution for melting on x >= 0, t > 0.

    Boundary/initial conditions:
      T(0, t) = T_w > T_m (t > 0),  T(x, 0) = T_0 <= T_m (x > 0),  T(inf, t) = T_0.
    """

    material: PCMMaterial
    T_w: float
    T_0: float
    lam: float  # Unique positive root lambda* of F(lambda) = 0

    @property
    def nu(self) -> float:
        return math.sqrt(self.material.alpha_l / self.material.alpha_s)

    def interface_position(self, t: float | np.ndarray) -> float | np.ndarray:
        """Exact solid-liquid front location s(t) = 2 * lambda * sqrt(alpha_l * t)."""
        return 2.0 * self.lam * np.sqrt(self.material.alpha_l * np.asarray(t))

    def interface_velocity(self, t: float | np.ndarray) -> float | np.ndarray:
        """Exact front velocity ds/dt = lambda * sqrt(alpha_l / t)."""
        t_arr = np.asarray(t, dtype=float)
        if np.any(t_arr <= 0.0):
            raise ValueError("t must be strictly positive for interface_velocity.")
        return self.lam * np.sqrt(self.material.alpha_l / t_arr)

    def temperature(self, x: np.ndarray, t: float) -> np.ndarray:
        """Exact temperature profile T(x, t) for x >= 0, t > 0 (underflow-safe)."""
        if t <= 0.0:
            raise ValueError("t must be strictly positive for the similarity solution.")
        x_arr = np.asarray(x, dtype=float)
        s_t = float(self.interface_position(t))
        T_m = self.material.T_m

        xi_l = x_arr / (2.0 * math.sqrt(self.material.alpha_l * t))
        xi_s = x_arr / (2.0 * math.sqrt(self.material.alpha_s * t))

        T_l = self.T_w - (self.T_w - T_m) * erf(xi_l) / float(erf(self.lam))
        if T_m > self.T_0:
            # Evaluate erfc ratio only on solid points (x > s_t) where xi_s > nu*lam to avoid overflow
            xi_s_safe = np.maximum(xi_s, self.nu * self.lam)
            T_s = self.T_0 + (T_m - self.T_0) * _safe_erfc_ratio(xi_s_safe, self.nu * self.lam)
        else:
            T_s = np.full_like(x_arr, T_m)
        return np.where(x_arr <= s_t, T_l, T_s)

    def enthalpy(self, x: np.ndarray, t: float) -> np.ndarray:
        """Exact volumetric enthalpy H(x, t) [J/m^3] with H(T_m^-) = 0, H(T_m^+) = rho*L."""
        x_arr = np.asarray(x, dtype=float)
        s_t = float(self.interface_position(t))
        T = self.temperature(x_arr, t)
        m = self.material
        H_l = m.rho_L + m.rho * m.c_l * (T - m.T_m)
        H_s = m.rho * m.c_s * (T - m.T_m)
        return np.where(x_arr < s_t, H_l, H_s)

    def cell_averaged_enthalpy(
        self, x_edges: np.ndarray, t: float, n_quad: int = 16
    ) -> np.ndarray:
        """High-accuracy cell-averaged initial enthalpy [J/m^3] on finite-volume cells."""
        edges = np.asarray(x_edges, dtype=float)
        n_cells = len(edges) - 1
        s_t = float(self.interface_position(t))
        nodes, weights = np.polynomial.legendre.leggauss(n_quad)
        H_avg = np.empty(n_cells, dtype=float)

        def integrate_segment(a: float, b: float, is_liquid: bool) -> float:
            mid = 0.5 * (a + b)
            half = 0.5 * (b - a)
            pts = mid + half * nodes
            T = self.temperature(pts, t)
            m = self.material
            vals = (
                m.rho_L + m.rho * m.c_l * (T - m.T_m)
                if is_liquid
                else m.rho * m.c_s * (T - m.T_m)
            )
            return float(half * np.dot(weights, vals))

        for i in range(n_cells):
            a, b = float(edges[i]), float(edges[i + 1])
            dx = b - a
            if b <= s_t:
                H_avg[i] = integrate_segment(a, b, is_liquid=True) / dx
            elif a >= s_t:
                H_avg[i] = integrate_segment(a, b, is_liquid=False) / dx
            else:
                q_l = integrate_segment(a, s_t, is_liquid=True)
                q_s = integrate_segment(s_t, b, is_liquid=False)
                H_avg[i] = (q_l + q_s) / dx
        return H_avg

    def left_heat_flux(self, t: float | np.ndarray) -> float | np.ndarray:
        """Exact boundary heat flux entering at x = 0: q(0, t) = -k_l * dT_l/dx(0, t)."""
        t_arr = np.asarray(t, dtype=float)
        if np.any(t_arr <= 0.0):
            raise ValueError("t must be strictly positive for left_heat_flux.")
        m = self.material
        denom = math.sqrt(math.pi * m.alpha_l) * float(erf(self.lam))
        return m.k_l * (self.T_w - m.T_m) / (denom * np.sqrt(t_arr))

    def stefan_jump_residual(self, t: float) -> float:
        """Verify analytical Stefan condition residual at time t [W/m^2] (underflow-safe)."""
        if t <= 0.0:
            raise ValueError("t must be strictly positive for stefan_jump_residual.")
        m = self.material
        dT_l_dx = (
            -(self.T_w - m.T_m)
            * math.exp(-self.lam * self.lam)
            / (math.sqrt(math.pi * m.alpha_l * t) * float(erf(self.lam)))
        )
        # exp(-(nu*lam)^2) / erfc(nu*lam) = 1 / erfcx(nu*lam)
        dT_s_dx = (
            -(m.T_m - self.T_0)
            / (math.sqrt(math.pi * m.alpha_s * t) * float(erfcx(self.nu * self.lam)))
            if m.T_m > self.T_0
            else 0.0
        )
        lhs = -m.k_l * dT_l_dx + m.k_s * dT_s_dx
        rhs = m.rho_L * float(self.interface_velocity(t))
        return lhs - rhs


def solve_neumann_two_phase(
    material: PCMMaterial,
    T_w: float,
    T_0: float,
    rtol: float = 1e-14,
) -> NeumannSolution:
    """Solve for the unique positive root lambda* of the two-phase Neumann equation.

    Dynamically adapts both lower and upper search brackets to cover arbitrarily
    small or large Ste_l > 0 and Ste_s >= 0.
    """
    if T_w <= material.T_m:
        raise ValueError("Wall temperature T_w must exceed melting temperature T_m.")
    if T_0 > material.T_m:
        raise ValueError("Initial solid temperature T_0 must not exceed T_m.")

    ste_l = material.stefan_liquid(T_w)
    ste_s = material.stefan_solid(T_0)
    nu = math.sqrt(material.alpha_l / material.alpha_s)

    # Dynamic lower bracket: asymptotic balance near 0+ gives lam ~ sqrt(pi)*Ste_l / (2*(Ste_s/nu + 1))
    low = min(1e-6, 0.25 * math.sqrt(math.pi) * ste_l / max(2.0 * (ste_s / nu + 1.0), 1.0))
    low = max(low, 1e-300)
    while neumann_transcendental(low, ste_l, ste_s, nu) <= 0.0:
        low *= 0.1
        if low < 1e-300:
            raise RuntimeError("Failed to bracket positive lower bound for Neumann root.")

    high = max(1.0, low * 10.0)
    while neumann_transcendental(high, ste_l, ste_s, nu) > 0.0:
        high *= 2.0
        if high > 1e6:
            raise RuntimeError("Failed to bracket upper bound for Neumann root.")

    lam = float(
        brentq(
            neumann_transcendental,
            low,
            high,
            args=(ste_l, ste_s, nu),
            xtol=max(low * 1e-14, 1e-300),
            rtol=rtol,
        )
    )
    return NeumannSolution(material=material, T_w=T_w, T_0=T_0, lam=lam)
