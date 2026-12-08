import PcmEnthalpy.OrderedField

/-!
# Theorem 4.2: Exact Discrete Energy Defect of Lagged AHC vs. Secant AHC

Formalizes Section 4, Theorem 4.2 of `paper/pcm_enthalpy_analysis.tex`:
- **(i) Exact Global Energy Defect Identity** (Eq. 4.7):
  `Δx ∑ (H_ε(T^M) - H_ε(T^0)) - ∑_n Δt (q_{-1/2}^n - q_{N-1/2}^n) = ∑_n ∑_i Δx E_{defect,i}^n`.
- **(ii) Single-Step Band Crossing Identity** (Eq. 4.8):
  When `T_i^n ≤ T_m - ε` and `T_i^{n+1} ≥ T_m + ε` with symmetric profile `ψ`,
  `E_{defect} = +ρ L + ρ (c_l - c_s) (T^{n+1} - T_m)`.
- **Secant Conservative AHC Theorem**: replacing lagged `c_app(T_i^n)` with exact
  secant heat capacity `c_sec` yields `E_{defect,i}^n = 0` identically and exact
  global discrete energy balance.
- **Internal Cancellation Counterexample**: 2-cell state with `0` signed global
  residual yet `2 ρ L > 0` absolute local defect sum.
-/

namespace PcmEnthalpy

section AHCDefect

variable {R : Type} [OrderedField R]

/-- Eq. (4.6): Local volumetric energy defect `E_{defect,i}^n` (J/m³). -/
def ahcLocalDefect (ρ : R) (H_eps c_app : R → R) (T_old T_new : R) : R :=
  (H_eps T_new - H_eps T_old) - ρ * c_app T_old * (T_new - T_old)

/-- **Theorem 4.2(i) (Single-step Global Defect Identity)**:
    For ANY conservative face fluxes `q : Fin (N+1) → R` and ANY lagged AHC update
    `ρ * c_app(T_i) * (T_next_i - T_i) / Δt = (q_{i-1/2} - q_{i+1/2}) / Δx`,
    the global area-specific energy residual equals `∑_i Δx * E_{defect,i}`. -/
theorem theorem_4_2_i_step {N : Nat} (ρ Δx Δt : R) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (H_eps c_app : R → R)
    (T T_next : Fin N → R) (q : Fin (N + 1) → R)
    (hstep : ∀ i : Fin N,
      ρ * c_app (T i) * (T_next i - T i) / Δt = (q i.castSucc - q i.succ) / Δx) :
    Δx * finSum (fun i : Fin N => H_eps (T_next i) - H_eps (T i)) -
      Δt * (q ⟨0, Nat.zero_lt_succ N⟩ - q (Fin.last N)) =
    finSum (fun i : Fin N => Δx * ahcLocalDefect ρ H_eps c_app (T i) (T_next i)) := by
  have hcell : ∀ i : Fin N,
      Δx * (H_eps (T_next i) - H_eps (T i)) - Δt * (q i.castSucc - q i.succ) =
      Δx * ahcLocalDefect ρ H_eps c_app (T i) (T_next i) := by
    intro i
    have hmul := congrArg (fun x => Δx * (Δt * x)) (hstep i)
    have hlhs : Δx * (Δt * (ρ * c_app (T i) * (T_next i - T i) / Δt)) =
        Δx * (ρ * c_app (T i) * (T_next i - T i)) := by
      rw [mul_comm Δt _, div_mul_cancel (ne_of_gt hΔt)]
    have hrhs : Δx * (Δt * ((q i.castSucc - q i.succ) / Δx)) =
        Δt * (q i.castSucc - q i.succ) := by
      rw [← mul_assoc, mul_comm Δx Δt, mul_assoc, mul_comm Δx _, div_mul_cancel (ne_of_gt hΔx)]
    rw [hlhs, hrhs] at hmul
    unfold ahcLocalDefect
    rw [mul_sub Δx (H_eps (T_next i) - H_eps (T i)), hmul]
  have hsum := finSum_congr hcell
  rw [finSum_sub, finSum_const_mul, finSum_const_mul, finSum_telescoping] at hsum
  exact hsum

/-- **Theorem 4.2(i) (Multi-step Global Defect Identity, Eq. 4.7)**:
    Summing over `M` steps yields exact cumulative residual = space-time sum of local defects. -/
theorem theorem_4_2_i_multistep {N : Nat} (M : Nat) (ρ Δx Δt : R)
    (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (H_eps c_app : R → R)
    (T : Nat → Fin N → R) (q : Nat → Fin (N + 1) → R)
    (hstep : ∀ n : Nat, n < M → ∀ i : Fin N,
      ρ * c_app (T n i) * (T (n + 1) i - T n i) / Δt = (q n i.castSucc - q n i.succ) / Δx) :
    Δx * finSum (fun i : Fin N => H_eps (T M i) - H_eps (T 0 i)) -
      natSum M (fun n => Δt * (q n ⟨0, Nat.zero_lt_succ N⟩ - q n (Fin.last N))) =
    natSum M (fun n => finSum (fun i : Fin N =>
      Δx * ahcLocalDefect ρ H_eps c_app (T n i) (T (n + 1) i))) := by
  have htele : Δx * finSum (fun i : Fin N => H_eps (T M i) - H_eps (T 0 i)) =
      natSum M (fun n => Δx * finSum (fun i : Fin N => H_eps (T (n + 1) i) - H_eps (T n i))) := by
    rw [finSum_sub, mul_sub]
    have h1 := (natSum_telescoping M (fun n => Δx * finSum (fun i : Fin N => H_eps (T n i)))).symm
    rw [h1]
    apply natSum_congr
    intro n _
    rw [finSum_sub, mul_sub]
  rw [htele, ← natSum_sub]
  apply natSum_congr
  intro n hn
  exact theorem_4_2_i_step ρ Δx Δt hΔx hΔt H_eps c_app (T n) (T (n + 1)) (q n) (hstep n hn)

/-- **Theorem 4.2(ii) (Exact Single-Step Band Crossing Identity, Eq. 4.8)**:
    If a cell crosses `[T_m - ε, T_m + ε]` in one heating step with symmetric profile `ψ`
    (so `c_app(T_old) = c_s` and `H_eps(T_new) - H_eps(T_old) = ρ c_s (T_m - T_old) + ρ L + ρ c_l (T_new - T_m)`),
    then `E_defect = ρ L + ρ (c_l - c_s) (T_new - T_m)`. -/
theorem theorem_4_2_ii_band_crossing (ρ c_s c_l L T_m T_old T_new : R)
    (H_eps c_app : R → R)
    (hc_old : c_app T_old = c_s)
    (hH_jump : H_eps T_new - H_eps T_old =
      ρ * c_s * (T_m - T_old) + ρ * L + ρ * c_l * (T_new - T_m)) :
    ahcLocalDefect ρ H_eps c_app T_old T_new =
      ρ * L + ρ * (c_l - c_s) * (T_new - T_m) := by
  unfold ahcLocalDefect
  rw [hc_old, hH_jump]
  have hsplit : T_new - T_old = (T_new - T_m) + (T_m - T_old) :=
    (sub_add_sub_cancel T_new T_m T_old).symm
  rw [hsplit, left_distrib]
  -- Goal: (ρ c_s (T_m - T_old) + ρ L + ρ c_l (T_new - T_m)) - (ρ c_s (T_new - T_m) + ρ c_s (T_m - T_old))
  --     = ρ L + ρ (c_l - c_s) (T_new - T_m)
  have hdiff : ρ * c_l * (T_new - T_m) - ρ * c_s * (T_new - T_m) =
      ρ * (c_l - c_s) * (T_new - T_m) := by
    rw [← sub_mul, ← mul_sub]
  rw [← hdiff]
  let A := ρ * c_s * (T_m - T_old)
  let B := ρ * L
  let C := ρ * c_l * (T_new - T_m)
  let D := ρ * c_s * (T_new - T_m)
  change ((A + B) + C) - (D + A) = B + (C - D)
  rw [sub_def, neg_add, sub_def]
  calc ((A + B) + C) + (-D + -A)
      = (A + -A) + (B + (C + -D)) := by
          rw [add_assoc (A + B) C (-D + -A), ← add_assoc C (-D) (-A),
              add_comm (C + -D) (-A), ← add_assoc (A + B) (-A) (C + -D),
              add_assoc A B (-A), add_comm B (-A), ← add_assoc A (-A) B,
              add_assoc (A + -A) B (C + -D)]
    _ = (0 : R) + (B + (C + -D)) := by rw [add_right_neg]
    _ = B + (C + -D) := zero_add _

/-- Exact secant heat capacity `c_sec(T_old, T_new)` (Tubini et al. 2021):
    equals `(H_eps(T_new) - H_eps(T_old)) / (ρ (T_new - T_old))` when `T_new ≠ T_old`. -/
def c_secant (ρ : R) (H_eps c_app : R → R) (T_old T_new : R) : R :=
  if T_new = T_old then c_app T_old
  else (H_eps T_new - H_eps T_old) / (ρ * (T_new - T_old))

/-- **Secant Conservative AHC Exact Zero-Defect Theorem**:
    Replacing lagged `c_app(T_old)` with `c_secant` makes the discrete chain rule
    exact (`ρ c_sec (T_new - T_old) = H_eps(T_new) - H_eps(T_old)`), hence exact
    zero local defect and exact global First Law conservation! -/
theorem secant_ahc_exact_chain_rule (ρ : R) (hρ : (0 : R) < ρ)
    (H_eps c_app : R → R) (T_old T_new : R) :
    ρ * c_secant ρ H_eps c_app T_old T_new * (T_new - T_old) =
      H_eps T_new - H_eps T_old := by
  unfold c_secant
  by_cases heq : T_new = T_old
  · rw [if_pos heq, heq, sub_self, mul_zero, sub_self]
  · rw [if_neg heq]
    have hdt_ne : T_new - T_old ≠ (0 : R) := by
      intro h0
      have h1 : (T_new - T_old) + T_old = (0 : R) + T_old := congrArg (· + T_old) h0
      rw [sub_add_cancel, zero_add] at h1
      exact heq h1
    have hden_ne : ρ * (T_new - T_old) ≠ (0 : R) := by
      intro h0
      have h1 : OrderedField.inv ρ * (ρ * (T_new - T_old)) = (0 : R) := by rw [h0, mul_zero]
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hρ), one_mul] at h1
      exact hdt_ne h1
    calc ρ * ((H_eps T_new - H_eps T_old) / (ρ * (T_new - T_old))) * (T_new - T_old)
        = ((H_eps T_new - H_eps T_old) / (ρ * (T_new - T_old))) * (ρ * (T_new - T_old)) := by
            rw [mul_comm ρ _, mul_assoc]
      _ = H_eps T_new - H_eps T_old := div_mul_cancel hden_ne

/-- **Internal Cancellation Counterexample**:
    Two cells with opposite defects `+ρ L` (heating crossing) and `-ρ L` (cooling crossing)
    yield ZERO global signed defect while the absolute local defect sum is `2 ρ L > 0`. -/
theorem counterexample_defect_cancellation (ρ L : R) (hρ : (0 : R) < ρ) (hL : (0 : R) < L) :
    let E : Fin 2 → R := fun i => if i.val = 0 then ρ * L else -(ρ * L)
    finSum E = (0 : R) ∧
    (0 : R) < finSum (fun i => rabs (E i)) ∧
    finSum (fun i => rabs (E i)) = (2 : R) * (ρ * L) := by
  intro E
  have hρL_pos : (0 : R) < ρ * L := mul_pos hρ hL
  have hE0 : E ⟨0, by omega⟩ = ρ * L := rfl
  have hE1 : E ⟨1, by omega⟩ = -(ρ * L) := rfl
  have hsum : finSum E = E ⟨0, by omega⟩ + E ⟨1, by omega⟩ := by
    simp only [finSum_succ, finSum_zero, zero_add]; rfl
  have habs_sum : finSum (fun i => rabs (E i)) =
      rabs (E ⟨0, by omega⟩) + rabs (E ⟨1, by omega⟩) := by
    simp only [finSum_succ, finSum_zero, zero_add]; rfl
  have hsigned : finSum E = (0 : R) := by
    rw [hsum, hE0, hE1, add_right_neg]
  have habs_val : finSum (fun i => rabs (E i)) = (2 : R) * (ρ * L) := by
    rw [habs_sum, hE0, hE1]
    rw [rabs_of_nonneg (le_of_lt hρL_pos)]
    have hneg_le : -(ρ * L) ≤ (0 : R) := by
      have := neg_le_neg (le_of_lt hρL_pos); rw [neg_zero] at this; exact this
    rw [rabs_of_nonpos hneg_le, neg_neg, two_eq_one_add_one, right_distrib, one_mul]
  refine ⟨hsigned, ?_, habs_val⟩
  rw [habs_val]
  exact mul_pos zero_lt_two hρL_pos

end AHCDefect

end PcmEnthalpy
