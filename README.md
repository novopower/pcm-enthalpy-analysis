# Is the Enthalpy Method Really Optimal for PCM Engineering Simulation?

[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-blue.svg)](https://www.python.org/)
[![Tests](https://img.shields.io/badge/Verification%20Tests-17%2F17%20Passing-brightgreen.svg)](#verification--reproducibility)
[![Lean 4](https://img.shields.io/badge/Lean%204-22%20Theorems%20Verified%20(0%20sorry)-blueviolet.svg)](lean/Verify.lean)
[![Paper](https://img.shields.io/badge/Paper-AMS%20PDF-orange.svg)](paper/pcm_enthalpy_analysis.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> A self-contained mathematical analysis, **AMS-style LaTeX paper** ([`pcm_enthalpy_analysis.pdf`](paper/pcm_enthalpy_analysis.pdf)), and reproducible 1D Python benchmark suite evaluating **Kirchhoff–Enthalpy**, **Lagged & Secant-Conservative AHC**, **Landau Front-Tracking**, and **Mesh-Independent Non-Equilibrium Fisher–KPP Solidification**.

---

## Key Conclusions (Scoped to Proven Theory & 1D Benchmarks)

- **Where Conservative Enthalpy Excels**: For near-equilibrium phase-change problems focused on thermal storage and topological flexibility, fixed-grid conservative enthalpy (or matched **secant/corrected AHC**) enforces the discrete First Law up to the nonlinear solver tolerance ($10^{-16}$ to $10^{-13}$) and avoids the large positive/negative energy defects of uncorrected lagged AHC under coarse steps or narrow transition intervals.
- **Where Alternative Models Are Preferable**:
  1. **1D Smooth Sharp-Interface Melting**: Under a fixed fine time step ($\Delta t = 1.0\text{ s}$), **Landau boundary-immobilized front-tracking** achieves clean second-order spatial convergence in both front position (last-pair order **2.01**, $3.27 \times 10^{-5}$ error at 192 DOFs) and $L^2_x$ temperature (**2.01**, $1.12 \times 10^{-4}\text{ K}$), with zero Voller staircase oscillations — compared to Kirchhoff–Enthalpy's asymptotic first-order front rate (**1.10** on $N = 320 \to 640$, $2.43 \times 10^{-4}$ at 640 DOFs).
  2. **Supercooling & Recalescence**: Under passive, source-free cooling from uniform liquid, single-valued equilibrium enthalpy models face a **strict comparison-principle monotonicity obstruction** (Theorem 5.1) and cannot exhibit metastable supercooling or recalescence without adding an independent phase-state or thermal-history variable.

---

## Core Theorems Verified (in `paper/pcm_enthalpy_analysis.tex`)

| Theorem | Scope & Result | Automated Verification (`tests/`) |
| :--- | :--- | :--- |
| **Theorem 2.1** | Existence & uniqueness of the positive two-phase Neumann similarity root $\lambda^* > 0$ via Mills' ratio inequality (covering $\mathrm{Ste}_s \ge 0$). | `test_neumann_exact.py`: covers $\mathrm{Ste}_s = 0$ and extreme $T_w - T_m = 10^{-12}\text{ K}$ ($\lambda^* \approx 6.56 \times 10^{-14}$). |
| **Theorem 3.2** | Distributional equivalence between $\partial_t H = \partial_{xx}\Phi(H)$ and the classical sharp-interface Stefan jump condition (using unnormalized interface integration; allows $H \le 0$ in solid). | Matched against exact two-phase Neumann solution ($k_s/k_l = 2.33$). |
| **Theorem 4.1** | Discrete First Law (up to algebraic solver residual) & explicit order-preservation / $\ell^1$-contraction under sharp half-cell Dirichlet CFL $\alpha_{\max}\Delta t/\Delta x^2 \le 1/c_{\max}$ ($c_{\max}=4$ for $N=1$, $c_{\max}=3$ for $N \ge 2$). | `test_conservation_and_order.py`: tests $N=1$ CFL $1/4$, $\ell^1$ contraction, and implicit Newton failure guard (`max_iter=1` raises `RuntimeError`). |
| **Theorem 4.2** | Exact discrete energy defect identity for uncorrected lagged AHC (signed + absolute defects, single-step band crossing $+\rho L + \rho(c_l-c_s)(T^{n+1}-T_m)$, fixed-shape $C^2$ curvature scaling). | `test_conservation_and_order.py`: verifies global defect identity to $10^{-11}$, 3-cell explicit AHC DMP, and matched secant conservative AHC ($< 10^{-11}$). |
| **Theorem 5.1** | Supersolution & monotonicity obstruction for passive, source-free equilibrium Kirchhoff–Enthalpy cooling from uniform liquid; rules out supercooling and recalescence. | `test_supercooling.py`: verifies order-preservation on mushy neighbors and mesh-converged Fisher–KPP recalescence ($N = 40, 80, 160$). |

---

## Lean 4 Machine-Checked Verification (`lean/`)

All discrete conservation, constitutive Lipschitz, monotonicity, $\ell^1$-contraction, AHC defect, and passive-cooling obstruction results (22 theorems and counterexamples) are formally verified in Lean 4 with **zero external dependencies**, **zero `sorry`**, and **zero custom axioms** (including a constructive rational model proving axiom consistency):

- [`OrderedField.lean`](lean/PcmEnthalpy/OrderedField.lean): Self-contained ordered-field abstraction, finite sums, and exact telescoping identities.
- [`KirchhoffEnthalpy.lean`](lean/PcmEnthalpy/KirchhoffEnthalpy.lean): Constitutive identity $\Phi = K \circ \gamma$, monotonicity, $\alpha_{\max}$-Lipschitz continuity, and **Theorem 5.1(i)**.
- [`DiscreteConservation.lean`](lean/PcmEnthalpy/DiscreteConservation.lean): **Theorem 4.1(i)–(ii)** (discrete First Law, order preservation, $\ell^1$-contraction under sharp CFL $1/4$ for $N=1$ and $1/3$ for $N \ge 2$) plus the formal $N=1$ CFL $3/10$ counterexample.
- [`AHCDefect.lean`](lean/PcmEnthalpy/AHCDefect.lean): **Theorem 4.2(i)–(ii)**, exact zero-defect secant AHC chain rule, and the signed/absolute cancellation counterexample.
- [`SupercoolingObstruction.lean`](lean/PcmEnthalpy/SupercoolingObstruction.lean): **Theorem 5.1(ii)** (exact piecewise-linear Robin–Kirchhoff closure, kink-free global Lipschitz bound across $T_{\mathrm{wall}} = T_m$, supersolution induction) plus the 2-cell non-passive counterexample.
- [`RatInstance.lean`](lean/PcmEnthalpy/RatInstance.lean) & [`Verify.lean`](lean/Verify.lean): Constructive `OrderedField RatQ` instance and kernel `#print axioms` audit.

*(Continuous-calculus results — Theorem 2.1, Theorem 3.2, and the $C^2$ Taylor remainder in Theorem 4.2(iii) — are verified analytically in the paper and numerically via the 17-test Python suite.)*

---

## Reproducible 1D Benchmarks

### 1. Matched 1D Neumann Comparison (incl. Secant Conservative AHC) & Voller Staircase
In a coarse-step stress test ($\varepsilon = 0.15\text{ K}$, $\Delta t = 12.5\text{ s}$), uncorrected lagged AHC produces +153.8% spurious stored-energy gain ($+2.66\text{ mm}$ front overshoot; reducing $\Delta t$ to $0.5\text{ s}$ lowers this to 4.68%, and $\varepsilon = 0.5\text{ K}$, $\Delta t = 0.5\text{ s}$ to 0.58%). On the exact same $\varepsilon$ and $\Delta t$, **matched secant conservative AHC** restores $4.14 \times 10^{-13}$ conservation and cuts front error 23× to $0.116\text{ mm}$.

![Matched Neumann comparison](figures/fig1_neumann_comparison.png)

### 2. Fixed Fine-$\Delta t$ Spatial Convergence (up to $N = 640$) & Temperature $L^2_x$ Error
With fixed $\Delta t = 1.0\text{ s}$, Landau front-tracking achieves last-pair order **2.01** in both front location and $L^2_x$ temperature, while Kirchhoff–Enthalpy approaches asymptotic first order (**1.10** on $N = 320 \to 640$).

![Fixed-dt convergence and timing](figures/fig2_convergence_order.png)

### 3. Discrete First-Law Check: Lagged AHC vs. Secant AHC & Kirchhoff–Enthalpy
Converged implicit Kirchhoff–Enthalpy ($2.5 \times 10^{-16}$ to $9.8 \times 10^{-16}$) and secant conservative AHC ($1.1 \times 10^{-14}$ to $5.5 \times 10^{-13}$) satisfy the discrete First Law across $\Delta t \in [0.5, 40]\text{ s}$, while uncorrected lagged AHC exhibits up to 347% net global residual magnitude (and at $\varepsilon = 1.0\text{ K}$, $\Delta t = 40\text{ s}$, 8.3% net global residual magnitude hides 30.8% absolute local defects due to internal cancellation).

![Discrete energy conservation check](figures/fig3_energy_conservation.png)

### 4. Order-Preserving Equilibrium vs. Mesh-Converged Non-Equilibrium Recalescence
Using nominal $\mathrm{CH_3COONa\cdot 3H_2O}$ properties ($T_m = 58^\circ\mathrm{C}$, prescribed $T_{\mathrm{nuc}} = 43^\circ\mathrm{C}$, $\kappa_{\mathrm{kin}} = 0.02\text{ K}^{-1}\text{ s}^{-1}$, $D_\phi = 2.5 \times 10^{-7}\text{ m}^2\text{ s}^{-1}$), the order-preserving Kirchhoff equilibrium baseline cools monotonically, while the conservative Fisher–KPP model converges cleanly across $N = 40, 80, 160$ at both $x = 3\text{ mm}$ ($+9.35 \to +9.11 \to +8.99\text{ K}$) and extrapolated wall $x = 0$ ($+13.92 \to +13.83 \to +13.77\text{ K}$). Quantitative prediction of real salt hydrates still requires experimental calibration.

![Supercooling and mesh convergence](figures/fig4_supercooling_recalescence.png)

---

## Verification & Reproducibility

```bash
git clone https://github.com/novopower/pcm-enthalpy-analysis.git
cd pcm-enthalpy-analysis
pip install -e ".[dev]"

# Run all 17 verification tests (pytest or built-in unittest)
pytest -v
# Or:
PYTHONPATH=src python -m unittest discover -s tests -v

# Reproduce all 4 figures and figures/benchmark_summary.json
PYTHONPATH=src python experiments/run_all_benchmarks.py

# Machine-check all 22 Lean 4 theorems and counterexamples (zero external deps)
cd lean && lake build
```

## License

MIT License — see [LICENSE](LICENSE).
