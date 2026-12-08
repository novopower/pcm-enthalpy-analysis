"""Thermophysical parameters of representative Phase Change Materials (PCMs)."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class PCMMaterial:
    """Constant-density two-phase PCM properties in SI units.

    Note: The constant-density assumption (rho_s = rho_l = rho) is standard in
    the classical two-phase Stefan problem and fixed-grid enthalpy benchmarks.
    Density-jump effects (volume expansion / induced advection) are analyzed
    separately in Section 5.3 of the companion paper.
    """

    name: str
    rho: float  # Density [kg / m^3]
    c_s: float  # Solid specific heat capacity [J / (kg * K)]
    c_l: float  # Liquid specific heat capacity [J / (kg * K)]
    k_s: float  # Solid thermal conductivity [W / (m * K)]
    k_l: float  # Liquid thermal conductivity [W / (m * K)]
    L: float  # Latent heat of fusion [J / kg]
    T_m: float  # Equilibrium melting temperature [K]

    def __post_init__(self) -> None:
        for field_name in ("rho", "c_s", "c_l", "k_s", "k_l", "L"):
            if getattr(self, field_name) <= 0.0:
                raise ValueError(f"Material parameter {field_name} must be strictly positive.")

    @property
    def alpha_s(self) -> float:
        """Solid thermal diffusivity k_s / (rho * c_s) [m^2 / s]."""
        return self.k_s / (self.rho * self.c_s)

    @property
    def alpha_l(self) -> float:
        """Liquid thermal diffusivity k_l / (rho * c_l) [m^2 / s]."""
        return self.k_l / (self.rho * self.c_l)

    @property
    def alpha_max(self) -> float:
        """Maximum thermal diffusivity across both phases [m^2 / s]."""
        return max(self.alpha_s, self.alpha_l)

    @property
    def rho_L(self) -> float:
        """Volumetric latent heat rho * L [J / m^3]."""
        return self.rho * self.L

    def stefan_liquid(self, T_w: float) -> float:
        """Liquid-phase Stefan number Ste_l = c_l * (T_w - T_m) / L."""
        return self.c_l * (T_w - self.T_m) / self.L

    def stefan_solid(self, T_0: float) -> float:
        """Solid-phase Stefan number Ste_s = c_s * (T_m - T_0) / L."""
        return self.c_s * (self.T_m - T_0) / self.L


# Representative organic paraffin PCM (n-octadecane properties, distinct k_s != k_l and c_s != c_l)
OCTADECANE_PCM = PCMMaterial(
    name="n-Octadecane (Paraffin PCM)",
    rho=800.0,
    c_s=1800.0,
    c_l=2200.0,
    k_s=0.35,
    k_l=0.15,
    L=2.0e5,
    T_m=301.15,  # 28.0 °C
)

# Representative inorganic salt-hydrate PCM exhibiting strong supercooling
SODIUM_ACETATE_TRIHYDRATE = PCMMaterial(
    name="Sodium Acetate Trihydrate (CH3COONa·3H2O)",
    rho=1350.0,
    c_s=1900.0,
    c_l=2900.0,
    k_s=0.60,
    k_l=0.40,
    L=2.64e5,
    T_m=331.15,  # 58.0 °C
)
