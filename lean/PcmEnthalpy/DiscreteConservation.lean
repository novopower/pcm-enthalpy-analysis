import PcmEnthalpy.KirchhoffEnthalpy

/-!
# Theorem 4.1: Discrete Energy Conservation, Monotonicity & ℓ¹-Contraction

Formalizes Section 4, Theorem 4.1 of `paper/pcm_enthalpy_analysis.tex`:
- **(i) Discrete First Law** (Eq. 4.3): exact area-specific energy balance over
  any `N ≥ 1` cells and `M ≥ 0` steps for ANY conservative FVM flux sequence
  (covering both explicit `θ = 0` and exact implicit `θ = 1`).
- **(ii-a) Explicit Order Preservation**: under the sharp half-cell Dirichlet CFL
  `α_max * Δt / Δx² ≤ 1 / c_max` (`c_max = 4` for `N = 1`, `c_max = 3` for `N ≥ 2`),
  `H̃ ≤ H → G(H̃) ≤ G(H)` componentwise.
- **(ii-b) Discrete ℓ¹-Contraction** (Eq. 4.5): under the same sharp CFL,
  `∑_i |G_i(H) - G_i(H̃)| ≤ ∑_i |H_i - H̃_i|` for both `N = 1` and `N ≥ 2`.
- **Sharpness Counterexample (`N = 1`)**: proves formally that `α_max * Δt / Δx² = 3/10 ≤ 1/3`
  violates the discrete maximum principle on a single cell.
-/

namespace PcmEnthalpy

section DiscreteConservation

variable {R : Type} [OrderedField R]

/-- **Theorem 4.1(i) (Single-step Discrete First Law)**:
    Any FVM update `H_next i - H i = (Δt / Δx) * (q i - q (i+1))` satisfies
    exact telescoping area-specific energy conservation `Δx ∑ (H_next - H) = Δt (q_L - q_R)`. -/
theorem theorem_4_1_i_step {N : Nat} (Δx Δt : R) (hΔx : (0 : R) < Δx)
    (H H_next : Fin N → R) (q : Fin (N + 1) → R)
    (hstep : ∀ i : Fin N, H_next i - H i = (Δt / Δx) * (q i.castSucc - q i.succ)) :
    Δx * finSum (fun i : Fin N => H_next i - H i) =
      Δt * (q ⟨0, Nat.zero_lt_succ N⟩ - q (Fin.last N)) := by
  have h1 : finSum (fun i : Fin N => H_next i - H i) =
      (Δt / Δx) * finSum (fun i : Fin N => q i.castSucc - q i.succ) := by
    rw [finSum_congr hstep, finSum_const_mul]
  rw [h1, finSum_telescoping, ← mul_assoc]
  have hcancel : Δx * (Δt / Δx) = Δt := by
    rw [mul_comm, div_mul_cancel (ne_of_gt hΔx)]
  rw [hcancel]

/-- **Theorem 4.1(i) (Multi-step Discrete First Law, Eq. 4.3)**:
    Summing over `M` time steps gives exact cumulative energy balance for both
    explicit (`θ = 0`) and exact implicit (`θ = 1`) Kirchhoff–Enthalpy FVM schemes. -/
theorem theorem_4_1_i_multistep {N : Nat} (M : Nat) (Δx Δt : R) (hΔx : (0 : R) < Δx)
    (H : Nat → Fin N → R) (q : Nat → Fin (N + 1) → R)
    (hstep : ∀ n : Nat, n < M → ∀ i : Fin N,
      H (n + 1) i - H n i = (Δt / Δx) * (q n i.castSucc - q n i.succ)) :
    Δx * finSum (fun i : Fin N => H M i - H 0 i) =
      natSum M (fun n => Δt * (q n ⟨0, Nat.zero_lt_succ N⟩ - q n (Fin.last N))) := by
  have htot : ∀ n, Δx * finSum (H (n + 1)) - Δx * finSum (H n) =
      Δx * finSum (fun i : Fin N => H (n + 1) i - H n i) := by
    intro n; rw [finSum_sub, mul_sub]
  have htele : Δx * finSum (H M) - Δx * finSum (H 0) =
      natSum M (fun n => Δx * finSum (H (n + 1)) - Δx * finSum (H n)) :=
    (natSum_telescoping M (fun n => Δx * finSum (H n))).symm
  rw [finSum_sub, mul_sub, htele]
  apply natSum_congr
  intro n hn
  rw [htot n]
  exact theorem_4_1_i_step Δx Δt hΔx (H n) (H (n + 1)) (q n) (hstep n hn)

/-- Eq. (4.1): Discrete half-cell Dirichlet Kirchhoff face fluxes `q_{i-1/2}`
    for `N ≥ 1` cells (`k : Fin (N + 1)`). -/
def dirichletFlux (p : PCMParams R) {N : Nat} (hN : 0 < N) (Δx Φ_L Φ_R : R)
    (H : Fin N → R) (k : Fin (N + 1)) : R :=
  if hk0 : k.val = 0 then
    (2 : R) * (Φ_L - Phi p (H ⟨0, hN⟩)) / Δx
  else if hkN : k.val = N then
    (2 : R) * (Phi p (H ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) - Φ_R) / Δx
  else
    -(Phi p (H ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkN⟩) -
      Phi p (H ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one)
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkN)⟩)) / Δx

/-- Eq. (4.2) with `θ = 0`: Explicit Kirchhoff–Enthalpy update `G(H)`. -/
def explicitDirichletStep (p : PCMParams R) {N : Nat} (hN : 0 < N)
    (Δx Δt Φ_L Φ_R : R) (H : Fin N → R) (i : Fin N) : R :=
  H i + (Δt / Δx) *
    (dirichletFlux p hN Δx Φ_L Φ_R H i.castSucc -
     dirichletFlux p hN Δx Φ_L Φ_R H i.succ)

/-- Sharp half-cell Dirichlet CFL coefficient `c_max(N)`: `4` for `N = 1`, `3` for `N ≥ 2`. -/
def c_max (N : Nat) : R := if N = 1 then (4 : R) else (3 : R)

/-- Helper: key 1D monotone Lipschitz step `(b - c*lamR*Φ(b)) - (a - c*lamR*Φ(a)) ≥ 0`
    whenever `c * lamR * α_max ≤ 1` and `a ≤ b`. -/
theorem diag_monotone_step (p : PCMParams R) {c lamR a b : R}
    (hc : (0 : R) ≤ c) (hlam : (0 : R) ≤ lamR)
    (hcfl : c * lamR * α_max p ≤ (1 : R)) (hab : a ≤ b) :
    a - c * lamR * Phi p a ≤ b - c * lamR * Phi p b := by
  rw [← sub_nonneg]
  have hrearr : (b - c * lamR * Phi p b) - (a - c * lamR * Phi p a) =
      (b - a) - c * lamR * (Phi p b - Phi p a) := by
    rw [mul_sub]
    simp only [sub_def]
    rw [neg_add, neg_neg, neg_add, neg_neg]
    rw [add_assoc, ← add_assoc (-(c * lamR * Phi p b)) (-a),
        add_comm (-(c * lamR * Phi p b)) (-a), add_assoc (-a), ← add_assoc]
  rw [hrearr, sub_nonneg]
  have hlip : Phi p b - Phi p a ≤ α_max p * (b - a) := Phi_lipschitz p hab
  have h1 : c * lamR * (Phi p b - Phi p a) ≤ c * lamR * (α_max p * (b - a)) :=
    mul_le_mul_of_nonneg_left hlip (mul_nonneg hc hlam)
  have h2 : c * lamR * (α_max p * (b - a)) ≤ (1 : R) * (b - a) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcfl (sub_nonneg.mpr hab)
  rw [one_mul] at h2
  exact le_trans h1 h2

/-- Helper algebraic identity: `(Δt / Δx) * (X / Δx) = (Δt / (Δx * Δx)) * X`. -/
theorem dt_dx_mul_div_dx {Δx Δt X : R} (hΔx : (0 : R) < Δx) :
    (Δt / Δx) * (X / Δx) = (Δt / (Δx * Δx)) * X := by
  have hne : Δx ≠ (0 : R) := ne_of_gt hΔx
  rw [← div_div Δt Δx Δx hne hne]
  simp only [div_def]
  rw [mul_comm X (OrderedField.inv Δx), ← mul_assoc]

/-- **Theorem 4.1(ii-a) (Explicit Order Preservation under Sharp Half-Cell Dirichlet CFL)**:
    For ANY `N ≥ 1`, under `α_max * Δt / Δx² ≤ 1 / c_max(N)`,
    `(∀ i, H̃ i ≤ H i) → (∀ i, G(H̃) i ≤ G(H) i)`. -/
theorem theorem_4_1_ii_order_preserving (p : PCMParams R) {N : Nat} (hN : 0 < N)
    (Δx Δt Φ_L Φ_R : R) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (hcfl : α_max p * (Δt / (Δx * Δx)) ≤ (1 : R) / c_max N)
    (H H_tilde : Fin N → R) (hle : ∀ i, H_tilde i ≤ H i) :
    ∀ i : Fin N,
      explicitDirichletStep p hN Δx Δt Φ_L Φ_R H_tilde i ≤
      explicitDirichletStep p hN Δx Δt Φ_L Φ_R H i := by
  let lamR : R := Δt / (Δx * Δx)
  have hlam_pos : (0 : R) < lamR := div_pos hΔt (mul_pos hΔx hΔx)
  have hlam_nn : (0 : R) ≤ lamR := le_of_lt hlam_pos
  have hcmax_pos : (0 : R) < c_max N := by
    unfold c_max; split
    · exact zero_lt_four
    · exact zero_lt_three
  have hcfl_prod : c_max N * lamR * α_max p ≤ (1 : R) := by
    have h1 := (le_div_iff hcmax_pos).mp hcfl
    calc c_max N * lamR * α_max p
        = α_max p * lamR * c_max N := by
            rw [mul_comm (c_max N) lamR, mul_assoc, mul_comm (c_max N) (α_max p), ← mul_assoc, mul_comm lamR (α_max p)]
      _ ≤ (1 : R) := h1
  intro i
  unfold explicitDirichletStep
  by_cases hN1 : N = 1
  · -- Case N = 1: both faces are half-cell Dirichlet, self-coefficient is 4.
    have hi0 : i.val = 0 := by omega
    have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
    have hlast_eq : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N) = i := Fin.ext (by omega)
    have hqL : ∀ U : Fin N → R,
        dirichletFlux p hN Δx Φ_L Φ_R U i.castSucc = (2 : R) * (Φ_L - Phi p (U i)) / Δx := by
      intro U; unfold dirichletFlux
      have h0 : i.castSucc.val = 0 := by simp [hi0]
      rw [dif_pos h0, ← hi_eq]
    have hqR : ∀ U : Fin N → R,
        dirichletFlux p hN Δx Φ_L Φ_R U i.succ = (2 : R) * (Phi p (U i) - Φ_R) / Δx := by
      intro U; unfold dirichletFlux
      have hne0 : i.succ.val ≠ 0 := by simp [hi0]
      have heqN : i.succ.val = N := by simp [hi0, hN1]
      rw [dif_neg hne0, dif_pos heqN, hlast_eq]
    rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H]
    have hrewrite : ∀ U : Fin N → R,
        U i + (Δt / Δx) * ((2 : R) * (Φ_L - Phi p (U i)) / Δx - (2 : R) * (Phi p (U i) - Φ_R) / Δx) =
        (U i - (4 : R) * lamR * Phi p (U i)) + (2 : R) * lamR * (Φ_L + Φ_R) := by
      intro U
      rw [← sub_div, dt_dx_mul_div_dx hΔx]
      have halg : (2 : R) * (Φ_L - Phi p (U i)) - (2 : R) * (Phi p (U i) - Φ_R) =
          (2 : R) * (Φ_L + Φ_R) - (4 : R) * Phi p (U i) := by
        rw [mul_sub, mul_sub, left_distrib, four_eq_two_add_two, right_distrib]
        rw [sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, neg_add]
        rw [add_assoc, ← add_assoc (-((2 : R) * Phi p (U i))) (-((2 : R) * Phi p (U i))),
            add_comm (-((2 : R) * Phi p (U i)) + -((2 : R) * Phi p (U i))) ((2 : R) * Φ_R),
            ← add_assoc]
      rw [halg, mul_sub]
      have hcomm1 : lamR * ((2 : R) * (Φ_L + Φ_R)) = (2 : R) * lamR * (Φ_L + Φ_R) := by
        rw [← mul_assoc, mul_comm lamR (2 : R)]
      have hcomm2 : lamR * ((4 : R) * Phi p (U i)) = (4 : R) * lamR * Phi p (U i) := by
        rw [← mul_assoc, mul_comm lamR (4 : R)]
      rw [hcomm1, hcomm2, sub_def, sub_def, add_assoc, add_comm ((2 : R) * lamR * (Φ_L + Φ_R)) _, ← add_assoc]
    rw [hrewrite H_tilde, hrewrite H]
    have hc4 : (4 : R) * lamR * α_max p ≤ (1 : R) := by
      simpa [c_max, hN1] using hcfl_prod
    exact add_le_add_right (diag_monotone_step p (le_of_lt zero_lt_four) hlam_nn hc4 (hle i)) _
  · -- Case N ≥ 2: left cell (c=3), right cell (c=3), or interior cell (c=2 ≤ 3).
    have hc3 : (3 : R) * lamR * α_max p ≤ (1 : R) := by
      simpa [c_max, hN1] using hcfl_prod
    have hc2 : (2 : R) * lamR * α_max p ≤ (1 : R) := by
      have h2le3 : (2 : R) ≤ (3 : R) := by
        rw [three_eq_two_add_one]
        have := add_le_add_left (le_of_lt zero_lt_one) (2 : R)
        rw [add_zero] at this; exact this
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2le3 hlam_nn) (le_of_lt (α_max_pos p))) hc3
    by_cases hi0 : i.val = 0
    · -- Left boundary cell (i = 0, N ≥ 2): neighbor is cell 1, self-coefficient is 3.
      have h1lt : 1 < N := by omega
      let j1 : Fin N := ⟨1, h1lt⟩
      have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
      have hqL : ∀ U : Fin N → R,
          dirichletFlux p hN Δx Φ_L Φ_R U i.castSucc = (2 : R) * (Φ_L - Phi p (U i)) / Δx := by
        intro U; unfold dirichletFlux
        have h0 : i.castSucc.val = 0 := by simp [hi0]
        rw [dif_pos h0, ← hi_eq]
      have hqR : ∀ U : Fin N → R,
          dirichletFlux p hN Δx Φ_L Φ_R U i.succ = -(Phi p (U j1) - Phi p (U i)) / Δx := by
        intro U; unfold dirichletFlux
        have hne0 : i.succ.val ≠ 0 := by simp [hi0]
        have hneN : i.succ.val ≠ N := by simp [hi0]; omega
        rw [dif_neg hne0, dif_neg hneN]
        have hidx1 : (⟨i.succ.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) hneN⟩ : Fin N) = j1 :=
          Fin.ext (by simp [hi0, j1])
        have hidx0 : (⟨i.succ.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one)
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) hneN)⟩ : Fin N) = i :=
          Fin.ext (by simp [hi0])
        rw [hidx1, hidx0]
      rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H]
      have hrewrite : ∀ U : Fin N → R,
          U i + (Δt / Δx) * ((2 : R) * (Φ_L - Phi p (U i)) / Δx - -(Phi p (U j1) - Phi p (U i)) / Δx) =
          (U i - (3 : R) * lamR * Phi p (U i)) + (lamR * Phi p (U j1) + (2 : R) * lamR * Φ_L) := by
        intro U
        rw [← sub_div, dt_dx_mul_div_dx hΔx]
        have halg : (2 : R) * (Φ_L - Phi p (U i)) - -(Phi p (U j1) - Phi p (U i)) =
            (Phi p (U j1) + (2 : R) * Φ_L) - (3 : R) * Phi p (U i) := by
          rw [mul_sub, three_eq_two_add_one, right_distrib, one_mul]
          rw [sub_def, neg_neg, sub_def, sub_def, sub_def, neg_add]
          rw [add_assoc, ← add_assoc (-((2 : R) * Phi p (U i))) (Phi p (U j1)),
              add_comm (-((2 : R) * Phi p (U i))) (Phi p (U j1)),
              add_assoc (Phi p (U j1)), ← add_assoc,
              add_comm ((2 : R) * Φ_L) (Phi p (U j1))]
        rw [halg, mul_sub, left_distrib]
        have hcomm1 : lamR * ((2 : R) * Φ_L) = (2 : R) * lamR * Φ_L := by
          rw [← mul_assoc, mul_comm lamR (2 : R)]
        have hcomm2 : lamR * ((3 : R) * Phi p (U i)) = (3 : R) * lamR * Phi p (U i) := by
          rw [← mul_assoc, mul_comm lamR (3 : R)]
        rw [hcomm1, hcomm2, sub_def, sub_def,
            add_comm (lamR * Phi p (U j1) + (2 : R) * lamR * Φ_L) _, ← add_assoc]
      rw [hrewrite H_tilde, hrewrite H]
      apply add_le_add
      · exact diag_monotone_step p (le_of_lt zero_lt_three) hlam_nn hc3 (hle i)
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (Phi_mono p (hle j1)) hlam_nn) _
    · by_cases hiN : i.val = N - 1
      · -- Right boundary cell (i = N - 1, N ≥ 2): neighbor is cell N - 2, self-coefficient is 3.
        let jm : Fin N := ⟨i.val - 1, by omega⟩
        have hi_last : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N) = i := Fin.ext (by simp [hiN])
        have hqL : ∀ U : Fin N → R,
            dirichletFlux p hN Δx Φ_L Φ_R U i.castSucc = -(Phi p (U i) - Phi p (U jm)) / Δx := by
          intro U; unfold dirichletFlux
          have hne0 : i.castSucc.val ≠ 0 := by simp [hi0]
          have hneN : i.castSucc.val ≠ N := by simp; omega
          rw [dif_neg hne0, dif_neg hneN]
          have hidx1 : (⟨i.castSucc.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.castSucc.isLt) hneN⟩ : Fin N) = i :=
            Fin.ext rfl
          have hidx0 : (⟨i.castSucc.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one)
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.castSucc.isLt) hneN)⟩ : Fin N) = jm :=
            Fin.ext rfl
          rw [hidx1, hidx0]
        have hqR : ∀ U : Fin N → R,
            dirichletFlux p hN Δx Φ_L Φ_R U i.succ = (2 : R) * (Phi p (U i) - Φ_R) / Δx := by
          intro U; unfold dirichletFlux
          have hne0 : i.succ.val ≠ 0 := by simp
          have heqN : i.succ.val = N := by simp [hiN]; omega
          rw [dif_neg hne0, dif_pos heqN, hi_last]
        rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H]
        have hrewrite : ∀ U : Fin N → R,
            U i + (Δt / Δx) * (-(Phi p (U i) - Phi p (U jm)) / Δx - (2 : R) * (Phi p (U i) - Φ_R) / Δx) =
            (U i - (3 : R) * lamR * Phi p (U i)) + (lamR * Phi p (U jm) + (2 : R) * lamR * Φ_R) := by
          intro U
          rw [← sub_div, dt_dx_mul_div_dx hΔx]
          have halg : -(Phi p (U i) - Phi p (U jm)) - (2 : R) * (Phi p (U i) - Φ_R) =
              (Phi p (U jm) + (2 : R) * Φ_R) - (3 : R) * Phi p (U i) := by
            rw [mul_sub, three_eq_two_add_one, right_distrib, one_mul, neg_sub]
            rw [sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, neg_add]
            rw [add_assoc, ← add_assoc (-Phi p (U i)) (-((2 : R) * Phi p (U i))),
                add_comm (-Phi p (U i)) (-((2 : R) * Phi p (U i))),
                add_comm (-((2 : R) * Phi p (U i)) + -Phi p (U i)) ((2 : R) * Φ_R),
                ← add_assoc]
          rw [halg, mul_sub, left_distrib]
          have hcomm1 : lamR * ((2 : R) * Φ_R) = (2 : R) * lamR * Φ_R := by
            rw [← mul_assoc, mul_comm lamR (2 : R)]
          have hcomm2 : lamR * ((3 : R) * Phi p (U i)) = (3 : R) * lamR * Phi p (U i) := by
            rw [← mul_assoc, mul_comm lamR (3 : R)]
          rw [hcomm1, hcomm2, sub_def, sub_def,
              add_comm (lamR * Phi p (U jm) + (2 : R) * lamR * Φ_R) _, ← add_assoc]
        rw [hrewrite H_tilde, hrewrite H]
        apply add_le_add
        · exact diag_monotone_step p (le_of_lt zero_lt_three) hlam_nn hc3 (hle i)
        · exact add_le_add_right (mul_le_mul_of_nonneg_left (Phi_mono p (hle jm)) hlam_nn) _
      · -- Interior cell (0 < i < N - 1): neighbors i-1 and i+1, self-coefficient is 2.
        let jm : Fin N := ⟨i.val - 1, by omega⟩
        let jp : Fin N := ⟨i.val + 1, by omega⟩
        have hqL : ∀ U : Fin N → R,
            dirichletFlux p hN Δx Φ_L Φ_R U i.castSucc = -(Phi p (U i) - Phi p (U jm)) / Δx := by
          intro U; unfold dirichletFlux
          have hne0 : i.castSucc.val ≠ 0 := by simp [hi0]
          have hneN : i.castSucc.val ≠ N := by simp; omega
          rw [dif_neg hne0, dif_neg hneN]
          have hidx1 : (⟨i.castSucc.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.castSucc.isLt) hneN⟩ : Fin N) = i :=
            Fin.ext rfl
          have hidx0 : (⟨i.castSucc.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one)
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.castSucc.isLt) hneN)⟩ : Fin N) = jm :=
            Fin.ext rfl
          rw [hidx1, hidx0]
        have hqR : ∀ U : Fin N → R,
            dirichletFlux p hN Δx Φ_L Φ_R U i.succ = -(Phi p (U jp) - Phi p (U i)) / Δx := by
          intro U; unfold dirichletFlux
          have hne0 : i.succ.val ≠ 0 := by simp
          have hneN : i.succ.val ≠ N := by simp; omega
          rw [dif_neg hne0, dif_neg hneN]
          have hidx1 : (⟨i.succ.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) hneN⟩ : Fin N) = jp :=
            Fin.ext rfl
          have hidx0 : (⟨i.succ.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.zero_lt_one)
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.succ.isLt) hneN)⟩ : Fin N) = i :=
            Fin.ext (by simp)
          rw [hidx1, hidx0]
        rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H]
        have hrewrite : ∀ U : Fin N → R,
            U i + (Δt / Δx) * (-(Phi p (U i) - Phi p (U jm)) / Δx - -(Phi p (U jp) - Phi p (U i)) / Δx) =
            (U i - (2 : R) * lamR * Phi p (U i)) + (lamR * Phi p (U jm) + lamR * Phi p (U jp)) := by
          intro U
          rw [← sub_div, dt_dx_mul_div_dx hΔx]
          have halg : -(Phi p (U i) - Phi p (U jm)) - -(Phi p (U jp) - Phi p (U i)) =
              (Phi p (U jm) + Phi p (U jp)) - (2 : R) * Phi p (U i) := by
            rw [neg_sub, two_eq_one_add_one, right_distrib, one_mul]
            rw [sub_def, neg_neg, sub_def, sub_def, sub_def, neg_add]
            rw [add_assoc, ← add_assoc (-Phi p (U i)) (Phi p (U jp)),
                add_comm (-Phi p (U i)) (Phi p (U jp)),
                add_assoc (Phi p (U jp)), ← add_assoc]
          rw [halg, mul_sub, left_distrib]
          have hcomm : lamR * ((2 : R) * Phi p (U i)) = (2 : R) * lamR * Phi p (U i) := by
            rw [← mul_assoc, mul_comm lamR (2 : R)]
          rw [hcomm, sub_def, sub_def,
              add_comm (lamR * Phi p (U jm) + lamR * Phi p (U jp)) _, ← add_assoc]
        rw [hrewrite H_tilde, hrewrite H]
        apply add_le_add
        · exact diag_monotone_step p (le_of_lt zero_lt_two) hlam_nn hc2 (hle i)
        · exact add_le_add
            (mul_le_mul_of_nonneg_left (Phi_mono p (hle jm)) hlam_nn)
            (mul_le_mul_of_nonneg_left (Phi_mono p (hle jp)) hlam_nn)

/-- **Theorem 4.1(ii-b) (Discrete ℓ¹-Contraction, Eq. 4.5)**:
    For ANY `N ≥ 1` under the sharp half-cell Dirichlet CFL condition,
    `∑_i |G_i(H) - G_i(H̃)| ≤ ∑_i |H_i - H̃_i|` for any `H, H̃` sharing `(Φ_L, Φ_R)`. -/
theorem theorem_4_1_ii_l1_contraction (p : PCMParams R) {N : Nat} (hN : 0 < N)
    (Δx Δt Φ_L Φ_R : R) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (hcfl : α_max p * (Δt / (Δx * Δx)) ≤ (1 : R) / c_max N)
    (H H_tilde : Fin N → R) :
    finSum (fun i : Fin N =>
      rabs (explicitDirichletStep p hN Δx Δt Φ_L Φ_R H i -
            explicitDirichletStep p hN Δx Δt Φ_L Φ_R H_tilde i)) ≤
    finSum (fun i : Fin N => rabs (H i - H_tilde i)) := by
  let G := explicitDirichletStep p hN Δx Δt Φ_L Φ_R
  let U : Fin N → R := fun i => rmax (H i) (H_tilde i)
  let V : Fin N → R := fun i => rmin (H i) (H_tilde i)
  have hVH : ∀ i, V i ≤ H i := fun i => rmin_le_left _ _
  have hVHt : ∀ i, V i ≤ H_tilde i := fun i => rmin_le_right _ _
  have hHU : ∀ i, H i ≤ U i := fun i => le_rmax_left _ _
  have hHtU : ∀ i, H_tilde i ≤ U i := fun i => le_rmax_right _ _
  have hVU : ∀ i, V i ≤ U i := fun i => le_trans (hVH i) (hHU i)
  have hmono := theorem_4_1_ii_order_preserving p hN Δx Δt Φ_L Φ_R hΔx hΔt hcfl
  have hpt : ∀ i : Fin N, rabs (G H i - G H_tilde i) ≤ G U i - G V i := fun i =>
    rabs_sub_le_of_le_of_le (hmono H V hVH i) (hmono U H hHU i)
      (hmono H_tilde V hVHt i) (hmono U H_tilde hHtU i)
  have hstep_sum : ∀ W : Fin N → R,
      finSum (fun i : Fin N => G W i - W i) =
      (Δt / Δx) * (dirichletFlux p hN Δx Φ_L Φ_R W ⟨0, Nat.zero_lt_succ N⟩ -
                   dirichletFlux p hN Δx Φ_L Φ_R W (Fin.last N)) := by
    intro W
    have hcons := theorem_4_1_i_step Δx Δt hΔx W (G W) (dirichletFlux p hN Δx Φ_L Φ_R W)
      (fun i => by unfold G explicitDirichletStep; rw [add_comm, add_sub_cancel])
    have hne : Δx ≠ (0 : R) := ne_of_gt hΔx
    have hdiv := congrArg (fun x => x / Δx) hcons
    rw [mul_comm Δx _, mul_div_cancel hne] at hdiv
    rw [hdiv, div_def, div_def, mul_assoc, mul_comm (dirichletFlux p hN Δx Φ_L Φ_R W ⟨0, Nat.zero_lt_succ N⟩ -
      dirichletFlux p hN Δx Φ_L Φ_R W (Fin.last N)) (OrderedField.inv Δx), ← mul_assoc]
  have hsum_diff : finSum (fun i : Fin N => G U i - G V i) -
      finSum (fun i : Fin N => U i - V i) =
      (Δt / Δx) *
        ((dirichletFlux p hN Δx Φ_L Φ_R U ⟨0, Nat.zero_lt_succ N⟩ -
          dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩) -
         (dirichletFlux p hN Δx Φ_L Φ_R U (Fin.last N) -
          dirichletFlux p hN Δx Φ_L Φ_R V (Fin.last N))) := by
    have hre : finSum (fun i : Fin N => G U i - G V i) - finSum (fun i : Fin N => U i - V i) =
        finSum (fun i : Fin N => G U i - U i) - finSum (fun i : Fin N => G V i - V i) := by
      rw [finSum_sub, finSum_sub, finSum_sub, finSum_sub]
      rw [sub_def, sub_def, sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, neg_add, neg_neg]
      rw [add_assoc, ← add_assoc (-finSum (G V)) (-finSum U),
          add_comm (-finSum (G V)) (-finSum U), add_assoc (-finSum U), ← add_assoc]
    rw [hre, hstep_sum U, hstep_sum V, ← mul_sub]
    congr 1
    rw [sub_def, sub_def, sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, neg_add, neg_neg]
    rw [add_assoc, ← add_assoc (-dirichletFlux p hN Δx Φ_L Φ_R U (Fin.last N))
          (-dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩),
        add_comm (-dirichletFlux p hN Δx Φ_L Φ_R U (Fin.last N))
          (-dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩),
        add_assoc (-dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩), ← add_assoc]
  -- Evaluate left and right boundary flux differences (valid for BOTH N = 1 and N ≥ 2!)
  let i0 : Fin N := ⟨0, hN⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have hq0 : ∀ W : Fin N → R,
      dirichletFlux p hN Δx Φ_L Φ_R W ⟨0, Nat.zero_lt_succ N⟩ =
      (2 : R) * (Φ_L - Phi p (W i0)) / Δx := by
    intro W; unfold dirichletFlux; rw [dif_pos rfl]
  have hqN : ∀ W : Fin N → R,
      dirichletFlux p hN Δx Φ_L Φ_R W (Fin.last N) =
      (2 : R) * (Phi p (W iLast) - Φ_R) / Δx := by
    intro W; unfold dirichletFlux
    have hne0 : (Fin.last N).val ≠ 0 := by simp [Fin.last]; omega
    have heqN : (Fin.last N).val = N := rfl
    rw [dif_neg hne0, dif_pos heqN]
  have hleft_le0 :
      dirichletFlux p hN Δx Φ_L Φ_R U ⟨0, Nat.zero_lt_succ N⟩ -
      dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩ ≤ (0 : R) := by
    rw [hq0 U, hq0 V, ← sub_div, ← mul_sub]
    have hsub : (Φ_L - Phi p (U i0)) - (Φ_L - Phi p (V i0)) = -(Phi p (U i0) - Phi p (V i0)) := by
      rw [sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, neg_add, neg_neg]
      rw [add_assoc, add_comm (-Phi p (U i0)) (-Φ_L + Phi p (V i0)), ← add_assoc,
          ← add_assoc Φ_L (-Φ_L) (Phi p (V i0)), add_right_neg, zero_add, add_comm]
    rw [hsub, mul_neg, ← neg_nonneg]
    have hneg_div : -(-((2 : R) * (Phi p (U i0) - Phi p (V i0))) / Δx) =
        ((2 : R) * (Phi p (U i0) - Phi p (V i0))) / Δx := by
      rw [div_def, neg_mul, neg_neg, div_def]
    rw [hneg_div]
    exact div_nonneg (mul_nonneg (le_of_lt zero_lt_two) (sub_nonneg.mpr (Phi_mono p (hVU i0)))) hΔx
  have hright_ge0 :
      (0 : R) ≤ dirichletFlux p hN Δx Φ_L Φ_R U (Fin.last N) -
                dirichletFlux p hN Δx Φ_L Φ_R V (Fin.last N) := by
    rw [hqN U, hqN V, ← sub_div, ← mul_sub]
    have hsub : (Phi p (U iLast) - Φ_R) - (Phi p (V iLast) - Φ_R) = Phi p (U iLast) - Phi p (V iLast) := by
      rw [sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg, add_assoc,
          ← add_assoc (-Φ_R) (-Phi p (V iLast)) Φ_R, add_comm (-Φ_R) (-Phi p (V iLast)),
          add_assoc (-Phi p (V iLast)) (-Φ_R) Φ_R, add_left_neg, add_zero]
    rw [hsub]
    exact div_nonneg (mul_nonneg (le_of_lt zero_lt_two) (sub_nonneg.mpr (Phi_mono p (hVU iLast)))) hΔx
  have hbdry_le0 :
      (dirichletFlux p hN Δx Φ_L Φ_R U ⟨0, Nat.zero_lt_succ N⟩ -
       dirichletFlux p hN Δx Φ_L Φ_R V ⟨0, Nat.zero_lt_succ N⟩) -
      (dirichletFlux p hN Δx Φ_L Φ_R U (Fin.last N) -
       dirichletFlux p hN Δx Φ_L Φ_R V (Fin.last N)) ≤ (0 : R) := by
    have := sub_le_sub hleft_le0 hright_ge0
    rw [sub_self] at this; exact this
  have hdiff_le0 : finSum (fun i : Fin N => G U i - G V i) -
      finSum (fun i : Fin N => U i - V i) ≤ (0 : R) := by
    rw [hsum_diff, ← neg_nonneg, ← mul_neg]
    exact mul_nonneg (le_of_lt (div_pos hΔt hΔx)) (neg_nonneg.mpr hbdry_le0)
  have hGU_le_U : finSum (fun i : Fin N => G U i - G V i) ≤
      finSum (fun i : Fin N => U i - V i) := by
    have := add_le_add_right hdiff_le0 (finSum (fun i : Fin N => U i - V i))
    rw [sub_add_cancel, zero_add] at this; exact this
  have hUV_eq : finSum (fun i : Fin N => U i - V i) =
      finSum (fun i : Fin N => rabs (H i - H_tilde i)) :=
    finSum_congr (fun i => rmax_sub_rmin_eq_rabs (H i) (H_tilde i))
  rw [← hUV_eq]
  exact le_trans (finSum_le_finSum hpt) hGU_le_U

/-- **Sharpness Counterexample for `N = 1`**:
    With unit parameters (`ρ = c_s = c_l = k_s = k_l = L = 1`, `T_m = 0`), `Δx = 1`,
    `Δt = 3/10` (satisfying `α_max * Δt / Δx² = 3/10 ≤ 1/3`, violating `1/4`),
    both walls at `Φ_L = Φ_R = -10` and initial cell `H_0 = -11`, the single explicit
    step jumps to `-9.8 > -10`, overshooting both boundary walls! -/
theorem counterexample_N1_cfl_third (p : PCMParams R)
    (hαs : α_s p = (1 : R)) :
    let Δx : R := (1 : R)
    let Δt : R := (3 : R) / ((4 : R) + (4 : R) + (2 : R))
    let Φ_wall : R := -((4 : R) + (4 : R) + (2 : R))
    let H0 : R := Φ_wall - (1 : R)
    let H_next : R := H0 + (Δt / Δx) *
      ((2 : R) * (Φ_wall - Phi p H0) / Δx - (2 : R) * (Phi p H0 - Φ_wall) / Δx)
    Φ_wall < H_next := by
  intro Δx Δt Φ_wall H0 H_next
  have h10_pos : (0 : R) < (4 : R) + (4 : R) + (2 : R) :=
    add_pos (add_pos zero_lt_four zero_lt_four) zero_lt_two
  have hH0_neg : H0 < (0 : R) := by
    have hwall_neg : Φ_wall < (0 : R) := by
      rw [← neg_pos]
      change (0 : R) < -(-((4 : R) + (4 : R) + (2 : R)))
      rw [neg_neg]; exact h10_pos
    have : H0 < Φ_wall := by
      change Φ_wall - (1 : R) < Φ_wall
      have := add_lt_add_left (neg_pos.mp (by rw [neg_neg]; exact zero_lt_one)) Φ_wall
      rw [add_zero] at this; exact this
    exact lt_trans this hwall_neg
  have hPhiH0 : Phi p H0 = H0 := by
    unfold Phi; rw [if_pos hH0_neg, hαs, one_mul]
  have h1ne : (1 : R) ≠ (0 : R) := ne_of_gt zero_lt_one
  have hdiff : Φ_wall - H0 = (1 : R) := by
    have hsub_gen : ∀ x : R, x - (x - (1 : R)) = (1 : R) := by
      intro x; rw [sub_def, sub_def, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add]
    exact hsub_gen Φ_wall
  have hdiff2 : H0 - Φ_wall = -(1 : R) := by
    rw [← neg_sub, hdiff]
  have hflux : (2 : R) * (Φ_wall - Phi p H0) / Δx - (2 : R) * (Phi p H0 - Φ_wall) / Δx = (4 : R) := by
    rw [hPhiH0, hdiff, hdiff2, mul_one, mul_neg, mul_one]
    change (2 : R) / (1 : R) - (-(2 : R)) / (1 : R) = (4 : R)
    rw [div_def, div_def]
    have hinv1 : OrderedField.inv (1 : R) = (1 : R) := by
      have := mul_inv_cancel h1ne; rw [one_mul] at this; exact this
    rw [hinv1, mul_one, mul_one, sub_def, neg_neg, four_eq_two_add_two]
  have hnext_eq : H_next = Φ_wall + ((4 : R) * Δt - (1 : R)) := by
    change H0 + (Δt / (1 : R)) * ((2 : R) * (Φ_wall - Phi p H0) / (1 : R) -
      (2 : R) * (Phi p H0 - Φ_wall) / (1 : R)) = Φ_wall + ((4 : R) * Δt - (1 : R))
    rw [hflux]
    have hdiv1 : Δt / (1 : R) = Δt := by
      rw [div_def]
      have hinv1 : OrderedField.inv (1 : R) = (1 : R) := by
        have := mul_inv_cancel h1ne; rw [one_mul] at this; exact this
      rw [hinv1, mul_one]
    rw [hdiv1, mul_comm Δt (4 : R)]
    change (Φ_wall - (1 : R)) + (4 : R) * Δt = Φ_wall + ((4 : R) * Δt - (1 : R))
    rw [sub_def, sub_def, add_assoc, add_comm (-(1 : R)) ((4 : R) * Δt)]
  rw [hnext_eq]
  have h4dt_gt1 : (1 : R) < (4 : R) * Δt := by
    change (1 : R) < (4 : R) * ((3 : R) / ((4 : R) + (4 : R) + (2 : R)))
    rw [mul_div_assoc]
    have h12gt10 : (4 : R) + (4 : R) + (2 : R) < (4 : R) * (3 : R) := by
      have h43 : (4 : R) * (3 : R) = (4 : R) + (4 : R) + (4 : R) := by
        rw [three_eq_two_add_one, two_eq_one_add_one, left_distrib, left_distrib, mul_one, add_assoc]
      rw [h43]
      have h2lt4 : (2 : R) < (4 : R) := by
        rw [four_eq_two_add_two]
        have := add_lt_add_left zero_lt_two (2 : R); rw [add_zero] at this; exact this
      exact add_lt_add_left h2lt4 _
    have := mul_lt_mul_of_pos_right h12gt10 (inv_pos h10_pos)
    rw [mul_inv_cancel (ne_of_gt h10_pos)] at this
    exact this
  have hpos : (0 : R) < (4 : R) * Δt - (1 : R) := sub_pos.mpr h4dt_gt1
  have := add_lt_add_left hpos Φ_wall
  rw [add_zero] at this; exact this

end DiscreteConservation

end PcmEnthalpy
