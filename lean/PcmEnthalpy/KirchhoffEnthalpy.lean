import PcmEnthalpy.OrderedField

/-!
# Kirchhoff–Enthalpy Constitutive Laws & Theorem 5.1(i)

Formalizes Equations (3.1)–(3.2) of `paper/pcm_enthalpy_analysis.tex`:
- Equilibrium inverse temperature map `γ(H)` (continuous, monotone non-decreasing)
- Kirchhoff potential `K(T)` and composite `Φ(H) = K(γ(H))`
- Proof that `Φ` is monotone non-decreasing and globally `α_max`-Lipschitz
- Proof of **Theorem 5.1(i)**: `γ(H) < T_m → f_l(H) = 0` (no metastable liquid below `T_m`).
-/

namespace PcmEnthalpy

/-- Strictly positive thermophysical PCM parameters (Section 2 & Section 3). -/
structure PCMParams (R : Type) [OrderedField R] where
  ρ : R
  c_s : R
  c_l : R
  k_s : R
  k_l : R
  L : R
  T_m : R
  hρ : (0 : R) < ρ
  hc_s : (0 : R) < c_s
  hc_l : (0 : R) < c_l
  hk_s : (0 : R) < k_s
  hk_l : (0 : R) < k_l
  hL : (0 : R) < L

section Constitutive

variable {R : Type} [OrderedField R] (p : PCMParams R)

def ρL : R := p.ρ * p.L
def ρcs : R := p.ρ * p.c_s
def ρcl : R := p.ρ * p.c_l
def α_s : R := p.k_s / ρcs p
def α_l : R := p.k_l / ρcl p
def α_max : R := rmax (α_s p) (α_l p)

theorem ρL_pos : (0 : R) < ρL p := mul_pos p.hρ p.hL
theorem ρcs_pos : (0 : R) < ρcs p := mul_pos p.hρ p.hc_s
theorem ρcl_pos : (0 : R) < ρcl p := mul_pos p.hρ p.hc_l
theorem α_s_pos : (0 : R) < α_s p := div_pos p.hk_s (ρcs_pos p)
theorem α_l_pos : (0 : R) < α_l p := div_pos p.hk_l (ρcl_pos p)
theorem α_s_le_α_max : α_s p ≤ α_max p := le_rmax_left _ _
theorem α_l_le_α_max : α_l p ≤ α_max p := le_rmax_right _ _
theorem α_max_pos : (0 : R) < α_max p := lt_of_lt_of_le (α_s_pos p) (α_s_le_α_max p)

/-- Eq. (3.1): Equilibrium temperature `T = γ(H)`. -/
def gamma (H : R) : R :=
  if H < (0 : R) then p.T_m + H / ρcs p
  else if H ≤ ρL p then p.T_m
  else p.T_m + (H - ρL p) / ρcl p

/-- Kirchhoff potential `K(T) = ∫_{T_m}^T k(τ) dτ`. -/
def K_pot (T : R) : R :=
  if T < p.T_m then p.k_s * (T - p.T_m)
  else p.k_l * (T - p.T_m)

/-- Eq. (3.2): Kirchhoff–Enthalpy potential `Φ(H)`. -/
def Phi (H : R) : R :=
  if H < (0 : R) then α_s p * H
  else if H ≤ ρL p then (0 : R)
  else α_l p * (H - ρL p)

/-- Equilibrium liquid fraction `f_l(H) = clip(H / (ρ L), 0, 1)`. -/
def f_l (H : R) : R :=
  if H ≤ (0 : R) then (0 : R)
  else if H ≤ ρL p then H / ρL p
  else (1 : R)

/-- Exact identity `Φ(H) = K(γ(H))` for all `H : R`. -/
theorem Phi_eq_K_comp_gamma (H : R) : Phi p H = K_pot p (gamma p H) := by
  unfold Phi K_pot gamma
  by_cases h1 : H < (0 : R)
  · rw [if_pos h1, if_pos h1]
    have hneg : H / ρcs p < (0 : R) := by
      rw [← neg_pos]
      have hpos : (0 : R) < (-H) / ρcs p := div_pos (neg_pos.mpr h1) (ρcs_pos p)
      have heq : -(H / ρcs p) = (-H) / ρcs p := by
        rw [div_def, div_def, neg_mul]
      rw [heq]; exact hpos
    have hT : p.T_m + H / ρcs p < p.T_m := by
      have := add_lt_add_left hneg p.T_m
      rw [add_zero] at this; exact this
    rw [if_pos hT, add_comm p.T_m _, add_sub_cancel]
    unfold α_s
    rw [div_def, div_def, mul_assoc, mul_comm (H) _, ← mul_assoc]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : H ≤ ρL p
    · rw [if_pos h2, if_pos h2]
      have hnot : ¬ (p.T_m < p.T_m) := fun h => not_le_of_lt h (le_refl _)
      rw [if_neg hnot, sub_self, mul_zero]
    · rw [if_neg h2, if_neg h2]
      have hgt : ρL p < H := lt_of_not_le h2
      have hpos : (0 : R) < (H - ρL p) / ρcl p := div_pos (sub_pos.mpr hgt) (ρcl_pos p)
      have hT : ¬ (p.T_m + (H - ρL p) / ρcl p < p.T_m) := by
        intro hlt
        have hsum : p.T_m < p.T_m + (H - ρL p) / ρcl p := by
          have := add_lt_add_left hpos p.T_m
          rw [add_zero] at this; exact this
        exact not_le_of_lt (lt_trans hsum hlt) (le_refl _)
      rw [if_neg hT, add_comm p.T_m _, add_sub_cancel]
      unfold α_l
      rw [div_def, div_def, mul_assoc, mul_comm (H - ρL p) _, ← mul_assoc]

/-- Equilibrium temperature `γ` is monotone non-decreasing on all of `R`. -/
theorem gamma_mono {a b : R} (hab : a ≤ b) : gamma p a ≤ gamma p b := by
  unfold gamma
  by_cases ha1 : a < (0 : R)
  · rw [if_pos ha1]
    have ha_le_Tm : p.T_m + a / ρcs p ≤ p.T_m := by
      have hle : a / ρcs p ≤ (0 : R) := by
        rw [← neg_nonneg]
        have : -(a / ρcs p) = (-a) / ρcs p := by rw [div_def, div_def, neg_mul]
        rw [this]; exact div_nonneg (neg_nonneg.mpr (le_of_lt ha1)) (ρcs_pos p)
      have := add_le_add_left hle p.T_m; rw [add_zero] at this; exact this
    by_cases hb1 : b < (0 : R)
    · rw [if_pos hb1]
      exact add_le_add_left (div_le_div_of_nonneg_right hab (ρcs_pos p)) p.T_m
    · rw [if_neg hb1]
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2]; exact ha_le_Tm
      · rw [if_neg hb2]
        have hpos : (0 : R) ≤ (b - ρL p) / ρcl p :=
          div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2))) (ρcl_pos p)
        have hTm_le : p.T_m ≤ p.T_m + (b - ρL p) / ρcl p := by
          have := add_le_add_left hpos p.T_m; rw [add_zero] at this; exact this
        exact le_trans ha_le_Tm hTm_le
  · rw [if_neg ha1]
    have hb1 : ¬ (b < (0 : R)) := fun h => ha1 (lt_of_le_of_lt hab h)
    rw [if_neg hb1]
    by_cases ha2 : a ≤ ρL p
    · rw [if_pos ha2]
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2]; exact le_refl _
      · rw [if_neg hb2]
        have hpos : (0 : R) ≤ (b - ρL p) / ρcl p :=
          div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2))) (ρcl_pos p)
        have := add_le_add_left hpos p.T_m; rw [add_zero] at this; exact this
    · rw [if_neg ha2]
      have hb2 : ¬ (b ≤ ρL p) := fun h => ha2 (le_trans hab h)
      rw [if_neg hb2]
      exact add_le_add_left (div_le_div_of_nonneg_right (sub_le_sub hab (le_refl _)) (ρcl_pos p)) p.T_m

/-- Kirchhoff potential `Φ` is monotone non-decreasing on all of `R`. -/
theorem Phi_mono {a b : R} (hab : a ≤ b) : Phi p a ≤ Phi p b := by
  unfold Phi
  by_cases ha1 : a < (0 : R)
  · rw [if_pos ha1]
    have ha_le0 : α_s p * a ≤ (0 : R) := by
      rw [← neg_nonneg, ← mul_neg]
      exact mul_nonneg (le_of_lt (α_s_pos p)) (neg_nonneg.mpr (le_of_lt ha1))
    by_cases hb1 : b < (0 : R)
    · rw [if_pos hb1]
      exact mul_le_mul_of_nonneg_left hab (le_of_lt (α_s_pos p))
    · rw [if_neg hb1]
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2]; exact ha_le0
      · rw [if_neg hb2]
        have hb_ge0 : (0 : R) ≤ α_l p * (b - ρL p) :=
          mul_nonneg (le_of_lt (α_l_pos p)) (sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2)))
        exact le_trans ha_le0 hb_ge0
  · rw [if_neg ha1]
    have hb1 : ¬ (b < (0 : R)) := fun h => ha1 (lt_of_le_of_lt hab h)
    rw [if_neg hb1]
    by_cases ha2 : a ≤ ρL p
    · rw [if_pos ha2]
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2]; exact le_refl _
      · rw [if_neg hb2]
        exact mul_nonneg (le_of_lt (α_l_pos p)) (sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2)))
    · rw [if_neg ha2]
      have hb2 : ¬ (b ≤ ρL p) := fun h => ha2 (le_trans hab h)
      rw [if_neg hb2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hab (le_refl _)) (le_of_lt (α_l_pos p))

/-- Global `α_max`-Lipschitz bound on `Φ`: for all `a ≤ b`,
    `0 ≤ Φ(b) - Φ(a) ≤ α_max * (b - a)`. -/
theorem Phi_lipschitz {a b : R} (hab : a ≤ b) :
    Phi p b - Phi p a ≤ α_max p * (b - a) := by
  have hαs : α_s p ≤ α_max p := α_s_le_α_max p
  have hαl : α_l p ≤ α_max p := α_l_le_α_max p
  have hαm_nn : (0 : R) ≤ α_max p := le_of_lt (α_max_pos p)
  unfold Phi
  by_cases ha1 : a < (0 : R)
  · rw [if_pos ha1]
    by_cases hb1 : b < (0 : R)
    · rw [if_pos hb1, ← mul_sub]
      exact mul_le_mul_of_nonneg_right hαs (sub_nonneg.mpr hab)
    · rw [if_neg hb1]
      have hb0 : (0 : R) ≤ b := le_of_not_lt hb1
      have hnegan : (0 : R) ≤ -a := neg_nonneg.mpr (le_of_lt ha1)
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2, zero_sub, ← mul_neg]
        have h1 : α_s p * (-a) ≤ α_max p * (-a) := mul_le_mul_of_nonneg_right hαs hnegan
        have h2 : -a ≤ b - a := by
          have := add_le_add_right hb0 (-a); rw [zero_add] at this; exact this
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hαm_nn)
      · rw [if_neg hb2]
        have hbL : (0 : R) ≤ b - ρL p := sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2))
        have h1 : α_l p * (b - ρL p) ≤ α_max p * (b - ρL p) :=
          mul_le_mul_of_nonneg_right hαl hbL
        have h2 : -(α_s p * a) ≤ α_max p * (-a) := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_right hαs hnegan
        have hsum : α_l p * (b - ρL p) - α_s p * a ≤ α_max p * ((b - ρL p) + (-a)) := by
          rw [sub_def, left_distrib]
          exact add_le_add h1 h2
        have hlen : (b - ρL p) + (-a) ≤ b - a := by
          have hρL : (0 : R) ≤ ρL p := le_of_lt (ρL_pos p)
          have hsub : b - ρL p ≤ b := by
            have := sub_le_sub (le_refl b) hρL; rw [sub_zero] at this; exact this
          exact add_le_add_right hsub (-a)
        exact le_trans hsum (mul_le_mul_of_nonneg_left hlen hαm_nn)
  · rw [if_neg ha1]
    have hb1 : ¬ (b < (0 : R)) := fun h => ha1 (lt_of_le_of_lt hab h)
    rw [if_neg hb1]
    by_cases ha2 : a ≤ ρL p
    · rw [if_pos ha2]
      by_cases hb2 : b ≤ ρL p
      · rw [if_pos hb2, sub_self]
        exact mul_nonneg hαm_nn (sub_nonneg.mpr hab)
      · rw [if_neg hb2, sub_zero]
        have hbL : (0 : R) ≤ b - ρL p := sub_nonneg.mpr (le_of_lt (lt_of_not_le hb2))
        have h1 : α_l p * (b - ρL p) ≤ α_max p * (b - ρL p) :=
          mul_le_mul_of_nonneg_right hαl hbL
        have h2 : b - ρL p ≤ b - a := sub_le_sub (le_refl b) ha2
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hαm_nn)
    · rw [if_neg ha2]
      have hb2 : ¬ (b ≤ ρL p) := fun h => ha2 (le_trans hab h)
      rw [if_neg hb2, ← mul_sub]
      have heq : (b - ρL p) - (a - ρL p) = b - a := by
        rw [sub_def, sub_def, sub_def, neg_add, neg_neg, add_assoc,
            ← add_assoc (-ρL p) (-a) (ρL p), add_comm (-ρL p) (-a),
            add_assoc (-a) (-ρL p) (ρL p), add_left_neg, add_zero, sub_def]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hαl (sub_nonneg.mpr hab)

/-- **Theorem 5.1(i)**: Under the single-valued equilibrium law (3.1),
    any state with `T = γ(H) < T_m` has liquid fraction `f_l(H) = 0`. -/
theorem theorem_5_1_i (H : R) (hT : gamma p H < p.T_m) : f_l p H = (0 : R) := by
  have hHneg : H < (0 : R) := by
    refine Classical.byContradiction fun hnot => ?_
    have hHge0 : (0 : R) ≤ H := le_of_not_lt hnot
    have hTm_le : p.T_m ≤ gamma p H := by
      have h0 : gamma p (0 : R) = p.T_m := by
        unfold gamma
        have hlt : ¬ ((0 : R) < (0 : R)) := fun h => not_le_of_lt h (le_refl _)
        rw [if_neg hlt, if_pos (le_of_lt (ρL_pos p))]
      rw [← h0]
      exact gamma_mono p hHge0
    exact not_le_of_lt hT hTm_le
  unfold f_l
  rw [if_pos (le_of_lt hHneg)]

/-- Corollary of Theorem 5.1(i): no equilibrium state satisfies both `T < T_m` and `f_l = 1`. -/
theorem theorem_5_1_i_no_supercooled_liquid (H : R) :
    ¬ (gamma p H < p.T_m ∧ f_l p H = (1 : R)) := by
  intro ⟨hT, hf⟩
  have h0 : f_l p H = (0 : R) := theorem_5_1_i p H hT
  rw [h0] at hf
  exact ne_of_lt zero_lt_one hf

end Constitutive

end PcmEnthalpy
