"""Mathematical analysis and numerical benchmarks for Phase Change Material (PCM) models."""

from .materials import PCMMaterial, OCTADECANE_PCM, SODIUM_ACETATE_TRIHYDRATE
from .stefan_exact import NeumannSolution, solve_neumann_two_phase
from .enthalpy_solver import (
    EnthalpyResult,
    solve_enthalpy_explicit,
    solve_enthalpy_implicit,
)
from .ahc_solver import (
    AHCResult,
    solve_ahc_semi_implicit,
    solve_ahc_secant_conservative,
    solve_ahc_explicit,
)
from .landau_solver import LandauResult, solve_landau_front_tracking
from .supercooling_model import (
    SupercoolingResult,
    simulate_equilibrium_cooling,
    simulate_non_equilibrium_cooling,
)

__all__ = [
    "PCMMaterial",
    "OCTADECANE_PCM",
    "SODIUM_ACETATE_TRIHYDRATE",
    "NeumannSolution",
    "solve_neumann_two_phase",
    "EnthalpyResult",
    "solve_enthalpy_explicit",
    "solve_enthalpy_implicit",
    "AHCResult",
    "solve_ahc_semi_implicit",
    "solve_ahc_secant_conservative",
    "solve_ahc_explicit",
    "LandauResult",
    "solve_landau_front_tracking",
    "SupercoolingResult",
    "simulate_equilibrium_cooling",
    "simulate_non_equilibrium_cooling",
]
