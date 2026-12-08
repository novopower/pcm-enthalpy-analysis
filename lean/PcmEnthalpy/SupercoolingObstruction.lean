import PcmEnthalpy.DiscreteConservation

/-!
# Theorem 5.1(ii): Monotonicity Obstruction Under Passive Equilibrium Cooling

Formalizes Section 5.2, Theorem 5.1(ii) of `paper/pcm_enthalpy_analysis.tex`:
- Exact closed-form piecewise-linear Robin–Kirchhoff left wall solver `T_wall_robin`
  and boundary flux `q_left_robin` handling BOTH branches `T_wall ≥ T_m` and `T_wall < T_m`
  (rigorously bridging the kink `T_wall = T_m` WITHOUT assuming differentiability there!).
- Proof of exact Robin–Kirchhoff balance `h (T_amb - T_wall) = 2 (K(T_wall) - Φ(H_0)) / Δx`.
- Proof of global antitone & Lipschitz bound on `q_left_robin`:
  `0 ≤ q_{-1/2}(a) - q_{-1/2}(b) ≤ (2 / Δx) (Φ(b) - Φ(a))` for all `a ≤ b`.
- Proof that uniform liquid `H^0 ≡ H_init` (`H_init > ρ L`, `T_amb < T_init`) is a
  strict discrete supersolution: `G_Robin(H^0) ≤ H^0`.
- Proof that `G_Robin` is order-preserving under CFL `α_max * Δt / Δx² ≤ 1 / c_max(N)`.
- **Theorem 5.1(ii)**: For all `n : Nat` and all cells `i : Fin N`,
  `H^{n+1}_i ≤ H^n_i` and `T^{n+1}_i ≤ T^n_i` (recalescence is impossible!).
- **Counterexample (Necessity of Supersolution Hypothesis)**:
  Explicit 2-cell linear system `x_next = (I + (1/4) A) x` with `A = [[-3, 1], [2, -1]]`
  is order-preserving and strictly decreases total energy `x_0 + x_1`, yet from
  `x_0 = x_1 = 1` increases `x_1` to `5/4 > 1`.
-/

namespace PcmEnthalpy

section RobinCooling

variable {R : Type} [OrderedField R] (p : PCMParams R)

/-- Exact piecewise-linear Robin–Kirchhoff wall temperature `T_wall(Φ_0)` solving
    `h * (T_amb - T_wall) = 2 * (K(T_wall) - Φ_0) / Δx`.
    Threshold `Φ_crit = (Δx / 2) * h * (T_m - T_amb)` separates `T_wall ≥ T_m`
    (liquid branch `k_l`) from `T_wall < T_m` (solid branch `k_s`). -/
def Φ_crit (h Δx T_amb : R) : R :=
  (Δx / (2 : R)) * h * (p.T_m - T_amb)

def T_wall_robin (h Δx T_amb Φ0 : R) : R :=
  if Φ_crit p h Δx T_amb ≤ Φ0 then
    p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_l)
  else
    p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s)

/-- Robin–Kirchhoff left-wall heat flux `q_{-1/2}(Φ_0) = h * (T_amb - T_wall(Φ_0))`. -/
def q_left_of_Phi (h Δx T_amb Φ0 : R) : R :=
  h * (T_amb - T_wall_robin p h Δx T_amb Φ0)

/-- Denominator positivity on liquid & solid branches. -/
theorem denom_l_pos {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) :
    (0 : R) < Δx * h + (2 : R) * p.k_l :=
  add_pos (mul_pos hΔx hh) (mul_pos zero_lt_two p.hk_l)

theorem denom_s_pos {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) :
    (0 : R) < Δx * h + (2 : R) * p.k_s :=
  add_pos (mul_pos hΔx hh) (mul_pos zero_lt_two p.hk_s)

/-- Sign of numerator `N(Φ0) := 2 Φ0 + Δx h (T_amb - T_m)` matches `Φ0 - Φ_crit`. -/
theorem robin_num_eq (h Δx T_amb Φ0 : R) :
    (2 : R) * Φ0 + Δx * h * (T_amb - p.T_m) = (2 : R) * (Φ0 - Φ_crit p h Δx T_amb) := by
  unfold Φ_crit
  rw [mul_sub (2 : R)]
  have h2cancel : (2 : R) * ((Δx / (2 : R)) * h * (p.T_m - T_amb)) =
      Δx * h * (p.T_m - T_amb) := by
    rw [← mul_assoc (2 : R), ← mul_assoc (2 : R), mul_comm (2 : R) (Δx / (2 : R)),
        div_mul_cancel (ne_of_gt zero_lt_two)]
  rw [h2cancel, sub_def]
  congr 1
  change Δx * h * (T_amb - p.T_m) = -(Δx * h * (p.T_m - T_amb))
  rw [← mul_neg, neg_sub]

/-- Exact Robin–Kirchhoff balance holds identically across BOTH branches (including the kink):
    `h * (T_amb - T_wall) = 2 * (K(T_wall) - Φ0) / Δx`. -/
theorem robin_balance_holds {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx)
    (T_amb Φ0 : R) :
    h * (T_amb - T_wall_robin p h Δx T_amb Φ0) =
      (2 : R) * (K_pot p (T_wall_robin p h Δx T_amb Φ0) - Φ0) / Δx := by
  have hbranch : ∀ k : R, (0 : R) < k →
      let D := Δx * h + (2 : R) * k
      let dT := ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / D
      h * (T_amb - (p.T_m + dT)) = (2 : R) * (k * dT - Φ0) / Δx := by
    intro k hk D dT
    have hD_pos : (0 : R) < D := add_pos (mul_pos hΔx hh) (mul_pos zero_lt_two hk)
    have hD_ne : D ≠ (0 : R) := ne_of_gt hD_pos
    have hΔx_ne : Δx ≠ (0 : R) := ne_of_gt hΔx
    -- Multiply both sides by Δx * D:
    -- LHS * Δx = Δx h (T_amb - T_m) - Δx h dT
    -- RHS * Δx = 2 k dT - 2 Φ0
    -- Difference = Δx h (T_amb - T_m) + 2 Φ0 - (Δx h + 2 k) dT = 0!
    have hcancel_D : D * dT = (2 : R) * Φ0 + Δx * h * (T_amb - p.T_m) := by
      dsimp only [dT]; rw [mul_comm, div_mul_cancel hD_ne]
    have hΔx_eq : Δx * (h * (T_amb - (p.T_m + dT))) = (2 : R) * (k * dT - Φ0) := by
      have h1 : Δx * (h * (T_amb - (p.T_m + dT))) =
          Δx * h * (T_amb - p.T_m) - Δx * h * dT := by
        have hsub : T_amb - (p.T_m + dT) = (T_amb - p.T_m) - dT := by
          rw [sub_def, sub_def, sub_def, neg_add, add_assoc]
        rw [hsub, ← mul_assoc, mul_sub]
      rw [h1]
      apply add_right_cancel (c := Δx * h * dT + (2 : R) * Φ0)
      have hlhs_add : (Δx * h * (T_amb - p.T_m) - Δx * h * dT) + (Δx * h * dT + (2 : R) * Φ0) =
          (2 : R) * Φ0 + Δx * h * (T_amb - p.T_m) := by
        rw [← add_assoc, sub_add_cancel, add_comm]
      have hrhs_add : (2 : R) * (k * dT - Φ0) + (Δx * h * dT + (2 : R) * Φ0) = D * dT := by
        rw [mul_sub, ← mul_assoc]
        dsimp only [D]; rw [right_distrib]
        rw [sub_def, add_assoc, add_comm (-((2 : R) * Φ0)) (Δx * h * dT + (2 : R) * Φ0),
            add_assoc (Δx * h * dT) ((2 : R) * Φ0) (-((2 : R) * Φ0)), add_right_neg, add_zero, add_comm]
      rw [hlhs_add, hrhs_add, hcancel_D]
    have hdiv := congrArg (fun x => x / Δx) hΔx_eq
    rw [mul_comm Δx _, mul_div_cancel hΔx_ne] at hdiv
    exact hdiv
  unfold T_wall_robin K_pot
  by_cases hc : Φ_crit p h Δx T_amb ≤ Φ0
  · rw [if_pos hc]
    have hnum_nn : (0 : R) ≤ (2 : R) * Φ0 + Δx * h * (T_amb - p.T_m) := by
      rw [robin_num_eq]
      exact mul_nonneg (le_of_lt zero_lt_two) (sub_nonneg.mpr hc)
    have hdT_nn : (0 : R) ≤ ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_l) :=
      div_nonneg hnum_nn (denom_l_pos p hh hΔx)
    have hnot_lt : ¬ (p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) /
        (Δx * h + (2 : R) * p.k_l) < p.T_m) := by
      intro hlt
      have hge : p.T_m ≤ p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) /
          (Δx * h + (2 : R) * p.k_l) := by
        have := add_le_add_left hdT_nn p.T_m; rw [add_zero] at this; exact this
      exact not_le_of_lt hlt hge
    have hsub_l : (p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_l)) - p.T_m =
        ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_l) := by
      rw [add_comm p.T_m _, add_sub_cancel]
    rw [if_neg hnot_lt, hsub_l]
    exact hbranch p.k_l p.hk_l
  · rw [if_neg hc]
    have hnum_neg : (2 : R) * Φ0 + Δx * h * (T_amb - p.T_m) < (0 : R) := by
      rw [robin_num_eq, ← neg_pos, ← mul_neg, neg_sub]
      exact mul_pos zero_lt_two (sub_pos.mpr (lt_of_not_le hc))
    have hdT_neg : ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s) < (0 : R) := by
      rw [← neg_pos]
      have h1 : -(((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s)) =
          (-((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m))) / (Δx * h + (2 : R) * p.k_s) := by
        rw [div_def, div_def, neg_mul]
      rw [h1]
      exact div_pos (neg_pos.mpr hnum_neg) (denom_s_pos p hh hΔx)
    have hlt : p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) /
        (Δx * h + (2 : R) * p.k_s) < p.T_m := by
      have := add_lt_add_left hdT_neg p.T_m; rw [add_zero] at this; exact this
    have hsub_s : (p.T_m + ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s)) - p.T_m =
        ((2 : R) * Φ0 + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s) := by
      rw [add_comm p.T_m _, add_sub_cancel]
    rw [if_pos hlt, hsub_s]
    exact hbranch p.k_s p.hk_s

/-- Continuity across the kink: at `Φ0 = Φ_crit`, both branches give `T_wall = T_m`
    and `q_left = h * (T_amb - T_m)`. -/
theorem T_wall_at_crit {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) (T_amb : R) :
    T_wall_robin p h Δx T_amb (Φ_crit p h Δx T_amb) = p.T_m := by
  unfold T_wall_robin
  rw [if_pos (le_refl _), robin_num_eq, sub_self, mul_zero]
  rw [div_def, zero_mul, add_zero]

/-- Branch-wise slope bound: on a single linear branch `k > 0`, for any `Φa ≤ Φb`,
    `0 ≤ q_branch(Φa) - q_branch(Φb) ≤ (2 / Δx) * (Φb - Φa)`. -/
theorem robin_branch_lip {h Δx k Φa Φb : R}
    (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) (hk : (0 : R) < k) (hle : Φa ≤ Φb) :
    let D := Δx * h + (2 : R) * k
    let slope := ((2 : R) * h) / D
    (0 : R) ≤ slope * (Φb - Φa) ∧ slope * (Φb - Φa) ≤ ((2 : R) / Δx) * (Φb - Φa) := by
  intro D slope
  have hD_pos : (0 : R) < D := add_pos (mul_pos hΔx hh) (mul_pos zero_lt_two hk)
  have hslope_pos : (0 : R) < slope := div_pos (mul_pos zero_lt_two hh) hD_pos
  have hdiff_nn : (0 : R) ≤ Φb - Φa := sub_nonneg.mpr hle
  constructor
  · exact mul_nonneg (le_of_lt hslope_pos) hdiff_nn
  · apply mul_le_mul_of_nonneg_right _ hdiff_nn
    -- Show 2h / (Δx h + 2 k) ≤ 2 / Δx, i.e., 2h * Δx ≤ 2 * (Δx h + 2 k)
    rw [div_le_iff hD_pos, mul_comm ((2 : R) / Δx) D, mul_div_assoc, le_div_iff hΔx]
    have hlhs : (2 : R) * h * Δx = (2 : R) * (Δx * h) := by
      rw [mul_assoc, mul_comm h Δx]
    rw [hlhs]
    dsimp only [D]
    rw [mul_comm (Δx * h + (2 : R) * k) (2 : R), left_distrib]
    have h2k_nn : (0 : R) ≤ (2 : R) * ((2 : R) * k) :=
      mul_nonneg (le_of_lt zero_lt_two) (mul_nonneg (le_of_lt zero_lt_two) (le_of_lt hk))
    have := add_le_add_left h2k_nn ((2 : R) * (Δx * h))
    rw [add_zero] at this; exact this

/-- **Exact Global Antitone & Lipschitz Bound on Robin–Kirchhoff Left Flux (Across the Kink!)**:
    WITHOUT assuming differentiability at `T_wall = T_m`, for ALL `Φa ≤ Φb`:
    `0 ≤ q_{-1/2}(Φa) - q_{-1/2}(Φb) ≤ (2 / Δx) * (Φb - Φa)`. -/
theorem robin_flux_lip_and_antitone {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx)
    (T_amb Φa Φb : R) (hle : Φa ≤ Φb) :
    (0 : R) ≤ q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φb ∧
    q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φb ≤
      ((2 : R) / Δx) * (Φb - Φa) := by
  have hdiff_same : ∀ k : R, ∀ x y : R,
      h * (T_amb - (p.T_m + ((2 : R) * x + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * k))) -
      h * (T_amb - (p.T_m + ((2 : R) * y + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * k))) =
      (((2 : R) * h) / (Δx * h + (2 : R) * k)) * (y - x) := by
    intro k x y
    rw [← mul_sub]
    have hinner : (T_amb - (p.T_m + ((2 : R) * x + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * k))) -
        (T_amb - (p.T_m + ((2 : R) * y + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * k))) =
        ((2 : R) * (y - x)) / (Δx * h + (2 : R) * k) := by
      have hsub1 : ∀ u v : R, (T_amb - (p.T_m + u)) - (T_amb - (p.T_m + v)) = v - u := by
        intro u v
        simp only [sub_def, neg_add, neg_neg]
        rw [add_assoc T_amb (-p.T_m + -u), ← add_assoc (-p.T_m + -u) (-T_amb),
            add_comm (-p.T_m + -u) (-T_amb), add_assoc (-T_amb) (-p.T_m + -u),
            ← add_assoc T_amb (-T_amb), add_right_neg, zero_add,
            add_assoc (-p.T_m) (-u) (p.T_m + v), ← add_assoc (-u) p.T_m v,
            add_comm (-u) p.T_m, add_assoc p.T_m (-u) v,
            ← add_assoc (-p.T_m) p.T_m (-u + v), add_left_neg, zero_add, add_comm]
      rw [hsub1, ← sub_div]
      congr 1
      have hcancelC : ∀ A B C : R, (B + C) - (A + C) = B - A := by
        intro A B C
        simp only [sub_def]
        rw [neg_add, add_assoc, ← add_assoc C (-A) (-C), add_comm C (-A),
            add_assoc (-A) C (-C), add_right_neg, add_zero]
      rw [hcancelC ((2 : R) * x) ((2 : R) * y) (Δx * h * (T_amb - p.T_m)), ← mul_sub]
    rw [hinner]
    simp only [div_def]
    rw [← mul_assoc h, ← mul_assoc h, mul_comm h (2 : R),
        mul_assoc ((2 : R) * h) (y - x), mul_comm (y - x) (OrderedField.inv (Δx * h + (2 : R) * k)),
        ← mul_assoc]
  unfold q_left_of_Phi T_wall_robin
  by_cases ha : Φ_crit p h Δx T_amb ≤ Φa
  · have hb : Φ_crit p h Δx T_amb ≤ Φb := le_trans ha hle
    rw [if_pos ha, if_pos hb, hdiff_same p.k_l Φa Φb]
    exact robin_branch_lip hh hΔx p.hk_l hle
  · by_cases hb : Φ_crit p h Δx T_amb ≤ Φb
    · -- Cross-kink case: Φa < Φ_crit ≤ Φb! Split at Φ_crit using continuity!
      let Φc := Φ_crit p h Δx T_amb
      have hac : Φa ≤ Φc := le_of_lt (lt_of_not_le ha)
      have hcb : Φc ≤ Φb := hb
      have hsplit : q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φb =
          (q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φc) +
          (q_left_of_Phi p h Δx T_amb Φc - q_left_of_Phi p h Δx T_amb Φb) :=
        (sub_add_sub_cancel _ _ _).symm
      -- Rewrite the goal back to q_left_of_Phi form
      change (0 : R) ≤ q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φb ∧
        q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φb ≤ ((2 : R) / Δx) * (Φb - Φa)
      rw [hsplit]
      -- Left piece [Φa, Φc] uses solid branch k_s (since at Φc, T_wall = T_m on BOTH branches!)
      have hT_c_s : p.T_m + ((2 : R) * Φc + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s) = p.T_m := by
        dsimp only [Φc]; rw [robin_num_eq, sub_self, mul_zero, div_def, zero_mul, add_zero]
      have hleft_eq : q_left_of_Phi p h Δx T_amb Φa - q_left_of_Phi p h Δx T_amb Φc =
          (((2 : R) * h) / (Δx * h + (2 : R) * p.k_s)) * (Φc - Φa) := by
        unfold q_left_of_Phi
        rw [T_wall_at_crit p hh hΔx T_amb]
        unfold T_wall_robin; rw [if_neg ha]
        have hstep : h * (T_amb - (p.T_m + ((2 : R) * Φa + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s))) -
            h * (T_amb - p.T_m) =
            h * (T_amb - (p.T_m + ((2 : R) * Φa + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s))) -
            h * (T_amb - (p.T_m + ((2 : R) * Φc + Δx * h * (T_amb - p.T_m)) / (Δx * h + (2 : R) * p.k_s))) := by
          rw [hT_c_s]
        rw [hstep]
        exact hdiff_same p.k_s Φa Φc
      have hright_eq : q_left_of_Phi p h Δx T_amb Φc - q_left_of_Phi p h Δx T_amb Φb =
          (((2 : R) * h) / (Δx * h + (2 : R) * p.k_l)) * (Φb - Φc) := by
        unfold q_left_of_Phi T_wall_robin
        rw [if_pos (le_refl Φc), if_pos hb]
        exact hdiff_same p.k_l Φc Φb
      have hL := robin_branch_lip hh hΔx p.hk_s hac
      have hR := robin_branch_lip hh hΔx p.hk_l hcb
      rw [hleft_eq, hright_eq]
      constructor
      · exact add_nonneg hL.1 hR.1
      · have hsum := add_le_add hL.2 hR.2
        rw [← left_distrib, add_comm (Φc - Φa) (Φb - Φc), sub_add_sub_cancel] at hsum
        exact hsum
    · rw [if_neg ha, if_neg hb, hdiff_same p.k_s Φa Φb]
      exact robin_branch_lip hh hΔx p.hk_s hle

/-- At uniform liquid `H_init > ρ L` with `T_amb < γ(H_init)`, `q_{-1/2}(Φ(H_init)) < 0`. -/
theorem robin_flux_neg_at_init {h Δx : R} (hh : (0 : R) < h) (hΔx : (0 : R) < Δx)
    (T_amb H_init : R) (hliq : ρL p < H_init) (hcool : T_amb < gamma p H_init) :
    q_left_of_Phi p h Δx T_amb (Phi p H_init) < (0 : R) := by
  -- Use exact balance: q = h (T_amb - T_wall) = 2 (K(T_wall) - K(T_init)) / Δx.
  -- If q ≥ 0, then T_wall ≤ T_amb < T_init, so K(T_wall) < K(T_init), giving q < 0: contradiction!
  refine Classical.byContradiction fun hnot => ?_
  have hq_nn : (0 : R) ≤ q_left_of_Phi p h Δx T_amb (Phi p H_init) := le_of_not_lt hnot
  let Tw := T_wall_robin p h Δx T_amb (Phi p H_init)
  let Ti := gamma p H_init
  have hTw_le_Tamb : Tw ≤ T_amb := by
    have hdiff_nn : (0 : R) ≤ T_amb - Tw := by
      have := mul_le_mul_of_nonneg_left hq_nn (le_of_lt (inv_pos hh))
      unfold q_left_of_Phi at this
      rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hh), one_mul] at this
      exact this
    exact sub_nonneg.mp hdiff_nn
  have hTw_lt_Ti : Tw < Ti := lt_of_le_of_lt hTw_le_Tamb hcool
  -- Show K(Tw) < K(Ti) using strict monotonicity of K_pot
  have hK_lt : K_pot p Tw < K_pot p Ti := by
    have hTi_gt_Tm : p.T_m < Ti := by
      dsimp only [Ti]; unfold gamma
      have hnot_neg : ¬ (H_init < (0 : R)) := fun h => not_le_of_lt (lt_trans h (ρL_pos p)) (le_of_lt hliq)
      have hnot_mush : ¬ (H_init ≤ ρL p) := fun h => not_le_of_lt hliq h
      rw [if_neg hnot_neg, if_neg hnot_mush]
      have hpos : (0 : R) < (H_init - ρL p) / ρcl p := div_pos (sub_pos.mpr hliq) (ρcl_pos p)
      have := add_lt_add_left hpos p.T_m; rw [add_zero] at this; exact this
    unfold K_pot
    have hTi_nlt : ¬ (Ti < p.T_m) := fun h => not_le_of_lt (lt_trans hTi_gt_Tm h) (le_refl _)
    rw [if_neg hTi_nlt]
    by_cases hTw_lt : Tw < p.T_m
    · rw [if_pos hTw_lt]
      have hlhs_neg : p.k_s * (Tw - p.T_m) < (0 : R) := by
        rw [← neg_pos, ← mul_neg, neg_sub]
        exact mul_pos p.hk_s (sub_pos.mpr hTw_lt)
      have hrhs_pos : (0 : R) < p.k_l * (Ti - p.T_m) :=
        mul_pos p.hk_l (sub_pos.mpr hTi_gt_Tm)
      exact lt_trans hlhs_neg hrhs_pos
    · rw [if_neg hTw_lt]
      exact mul_lt_mul_of_pos_left (add_lt_add_right hTw_lt_Ti (-p.T_m)) p.hk_l
  have hbal : h * (T_amb - Tw) = (2 : R) * (K_pot p Tw - K_pot p Ti) / Δx := by
    have hb := robin_balance_holds p hh hΔx T_amb (Phi p H_init)
    have hphi : Phi p H_init = K_pot p Ti := Phi_eq_K_comp_gamma p H_init
    change h * (T_amb - Tw) = (2 : R) * (K_pot p Tw - Phi p H_init) / Δx at hb
    rw [hphi] at hb
    exact hb
  have hq_neg : q_left_of_Phi p h Δx T_amb (Phi p H_init) < (0 : R) := by
    change h * (T_amb - Tw) < (0 : R)
    rw [hbal, ← neg_pos]
    have h1 : -((2 : R) * (K_pot p Tw - K_pot p Ti) / Δx) =
        ((2 : R) * (K_pot p Ti - K_pot p Tw)) / Δx := by
      rw [div_def, div_def, ← neg_mul, ← mul_neg, neg_sub]
    rw [h1]
    exact div_pos (mul_pos zero_lt_two (sub_pos.mpr hK_lt)) hΔx
  exact not_le_of_lt hq_neg hq_nn

/-- Robin–left / Adiabatic–right face fluxes for passive equilibrium cooling (Theorem 5.1(ii)). -/
def robinAdiabaticFlux {N : Nat} (hN : 0 < N) (h Δx T_amb : R)
    (H : Fin N → R) (k : Fin (N + 1)) : R :=
  if hk0 : k.val = 0 then
    q_left_of_Phi p h Δx T_amb (Phi p (H ⟨0, hN⟩))
  else if hkN : k.val = N then
    (0 : R)
  else
    -(Phi p (H ⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkN⟩) -
      Phi p (H ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one)
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkN)⟩)) / Δx

/-- Explicit Kirchhoff–Robin passive cooling step `G_Robin(H)`. -/
def explicitRobinStep {N : Nat} (hN : 0 < N) (h Δx Δt T_amb : R)
    (H : Fin N → R) (i : Fin N) : R :=
  H i + (Δt / Δx) *
    (robinAdiabaticFlux p hN h Δx T_amb H i.castSucc -
     robinAdiabaticFlux p hN h Δx T_amb H i.succ)

/-- Iterated passive cooling trajectory `H^n = G_Robin^n(H^0)`. -/
def robinTrajectory {N : Nat} (hN : 0 < N) (h Δx Δt T_amb : R) (H0 : Fin N → R) :
    Nat → Fin N → R
  | 0 => H0
  | n + 1 => explicitRobinStep p hN h Δx Δt T_amb (robinTrajectory hN h Δx Δt T_amb H0 n)

/-- **Discrete Supersolution Property**: uniform liquid `H^0 ≡ H_init` satisfies
    `G_Robin(H^0) ≤ H^0` componentwise. -/
theorem robin_supersolution {N : Nat} (hN : 0 < N) {h Δx Δt : R}
    (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (T_amb H_init : R) (hliq : ρL p < H_init) (hcool : T_amb < gamma p H_init) :
    let H0 : Fin N → R := fun _ => H_init
    ∀ i : Fin N, explicitRobinStep p hN h Δx Δt T_amb H0 i ≤ H0 i := by
  intro H0 i
  unfold explicitRobinStep
  have hflux_right_zero : robinAdiabaticFlux p hN h Δx T_amb H0 i.succ = (0 : R) := by
    unfold robinAdiabaticFlux
    have hne0 : i.succ.val ≠ 0 := by simp
    rw [dif_neg hne0]
    by_cases hN_eq : i.succ.val = N
    · rw [dif_pos hN_eq]
    · rw [dif_neg hN_eq]
      dsimp only [H0]; rw [sub_self, neg_zero, div_def, zero_mul]
  rw [hflux_right_zero, sub_zero]
  by_cases hi0 : i.val = 0
  · have hqL : robinAdiabaticFlux p hN h Δx T_amb H0 i.castSucc =
        q_left_of_Phi p h Δx T_amb (Phi p H_init) := by
      unfold robinAdiabaticFlux
      have h0 : i.castSucc.val = 0 := by simp [hi0]
      rw [dif_pos h0]
    rw [hqL]
    have hqneg : q_left_of_Phi p h Δx T_amb (Phi p H_init) < (0 : R) :=
      robin_flux_neg_at_init p hh hΔx T_amb H_init hliq hcool
    have hterm_le0 : (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p H_init) ≤ (0 : R) := by
      rw [← neg_nonneg, ← mul_neg]
      exact mul_nonneg (le_of_lt (div_pos hΔt hΔx)) (neg_nonneg.mpr (le_of_lt hqneg))
    have := add_le_add_left hterm_le0 (H0 i)
    rw [add_zero] at this; exact this
  · have hqL : robinAdiabaticFlux p hN h Δx T_amb H0 i.castSucc = (0 : R) := by
      unfold robinAdiabaticFlux
      have hne0 : i.castSucc.val ≠ 0 := by simp [hi0]
      have hneN : i.castSucc.val ≠ N := by simp; omega
      rw [dif_neg hne0, dif_neg hneN]
      dsimp only [H0]; rw [sub_self, neg_zero, div_def, zero_mul]
    rw [hqL, mul_zero, add_zero]
    exact le_refl _

/-- **Explicit Order Preservation of `G_Robin`** under CFL `α_max * Δt / Δx² ≤ 1 / c_max(N)`:
    Uses the non-smooth kink-free Lipschitz bound `robin_flux_lip_and_antitone`! -/
theorem robin_order_preserving {N : Nat} (hN : 0 < N) {h Δx Δt : R}
    (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt) (T_amb : R)
    (hcfl : α_max p * (Δt / (Δx * Δx)) ≤ (1 : R) / c_max N)
    (H H_tilde : Fin N → R) (hle : ∀ i, H_tilde i ≤ H i) :
    ∀ i : Fin N,
      explicitRobinStep p hN h Δx Δt T_amb H_tilde i ≤
      explicitRobinStep p hN h Δx Δt T_amb H i := by
  let lamR : R := Δt / (Δx * Δx)
  have hlam_nn : (0 : R) ≤ lamR := le_of_lt (div_pos hΔt (mul_pos hΔx hΔx))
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
  have h2le3 : (2 : R) ≤ (3 : R) := by
    rw [three_eq_two_add_one]
    have := add_le_add_left (le_of_lt zero_lt_one) (2 : R); rw [add_zero] at this; exact this
  have h3le4 : (3 : R) ≤ (4 : R) := by
    rw [four_eq_two_add_two, three_eq_two_add_one, two_eq_one_add_one]
    have h1 : (1 : R) ≤ (1 : R) + (1 : R) := by
      have := add_le_add_left (le_of_lt zero_lt_one) (1 : R); rw [add_zero] at this; exact this
    exact add_le_add_left h1 _
  have hc3 : (3 : R) * lamR * α_max p ≤ (1 : R) := by
    unfold c_max at hcfl_prod
    by_cases hN1 : N = 1
    · rw [if_pos hN1] at hcfl_prod
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3le4 hlam_nn) (le_of_lt (α_max_pos p))) hcfl_prod
    · rw [if_neg hN1] at hcfl_prod; exact hcfl_prod
  have hc2 : (2 : R) * lamR * α_max p ≤ (1 : R) :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2le3 hlam_nn) (le_of_lt (α_max_pos p))) hc3
  have hc1 : (1 : R) * lamR * α_max p ≤ (1 : R) := by
    have h1le2 : (1 : R) ≤ (2 : R) := by
      rw [two_eq_one_add_one]
      have := add_le_add_left (le_of_lt zero_lt_one) (1 : R); rw [add_zero] at this; exact this
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1le2 hlam_nn) (le_of_lt (α_max_pos p))) hc2
  intro i
  unfold explicitRobinStep
  by_cases hN1 : N = 1
  · -- Case N = 1: left is Robin (Lipschitz ≤ 2/Δx), right is adiabatic (0).
    have hi0 : i.val = 0 := by omega
    have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
    have hqL : ∀ U : Fin N → R,
        robinAdiabaticFlux p hN h Δx T_amb U i.castSucc = q_left_of_Phi p h Δx T_amb (Phi p (U i)) := by
      intro U; unfold robinAdiabaticFlux
      have h0 : i.castSucc.val = 0 := by simp [hi0]
      rw [dif_pos h0, ← hi_eq]
    have hqR : ∀ U : Fin N → R,
        robinAdiabaticFlux p hN h Δx T_amb U i.succ = (0 : R) := by
      intro U; unfold robinAdiabaticFlux
      have hne0 : i.succ.val ≠ 0 := by simp [hi0]
      have heqN : i.succ.val = N := by simp [hi0, hN1]
      rw [dif_neg hne0, dif_pos heqN]
    rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H, sub_zero, sub_zero]
    rw [← sub_nonneg]
    have hre : (H i + (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i))) -
        (H_tilde i + (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i))) =
        (H i - H_tilde i) - (Δt / Δx) *
          (q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i)) -
           q_left_of_Phi p h Δx T_amb (Phi p (H i))) := by
      rw [mul_sub]
      simp only [sub_def]
      rw [neg_add, neg_add, neg_neg]
      rw [add_assoc, ← add_assoc ((Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i))) (-H_tilde i),
          add_comm ((Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i))) (-H_tilde i),
          add_assoc (-H_tilde i), ← add_assoc,
          add_comm ((Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i))) _]
    rw [hre, sub_nonneg]
    have hqbound := (robin_flux_lip_and_antitone p hh hΔx T_amb
      (Phi p (H_tilde i)) (Phi p (H i)) (Phi_mono p (hle i))).2
    have hstep1 := mul_le_mul_of_nonneg_left hqbound (le_of_lt (div_pos hΔt hΔx))
    have hstep2 : (Δt / Δx) * (((2 : R) / Δx) * (Phi p (H i) - Phi p (H_tilde i))) =
        (2 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) := by
      rw [← mul_assoc, dt_dx_mul_div_dx hΔx, mul_comm lamR (2 : R)]
    rw [hstep2] at hstep1
    have hdiag := diag_monotone_step p (le_of_lt zero_lt_two) hlam_nn hc2 (hle i)
    have hsub_le : (2 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) ≤ H i - H_tilde i := by
      have := sub_nonneg.mpr hdiag
      have hre2 : (H i - (2 : R) * lamR * Phi p (H i)) - (H_tilde i - (2 : R) * lamR * Phi p (H_tilde i)) =
          (H i - H_tilde i) - (2 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) := by
        rw [mul_sub]
        simp only [sub_def]
        rw [neg_add, neg_neg, neg_add, neg_neg]
        rw [add_assoc, ← add_assoc (-((2 : R) * lamR * Phi p (H i))) (-H_tilde i),
            add_comm (-((2 : R) * lamR * Phi p (H i))) (-H_tilde i), add_assoc (-H_tilde i), ← add_assoc]
      rw [hre2, sub_nonneg] at this; exact this
    exact le_trans hstep1 hsub_le
  · -- Case N ≥ 2
    by_cases hi0 : i.val = 0
    · -- Cell 0: left Robin (≤ 2/Δx), right interior neighbor cell 1 (1/Δx), total slope ≤ 3/Δx.
      have h1lt : 1 < N := by omega
      let j1 : Fin N := ⟨1, h1lt⟩
      have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
      have hqL : ∀ U : Fin N → R,
          robinAdiabaticFlux p hN h Δx T_amb U i.castSucc = q_left_of_Phi p h Δx T_amb (Phi p (U i)) := by
        intro U; unfold robinAdiabaticFlux
        have h0 : i.castSucc.val = 0 := by simp [hi0]
        rw [dif_pos h0, ← hi_eq]
      have hqR : ∀ U : Fin N → R,
          robinAdiabaticFlux p hN h Δx T_amb U i.succ = -(Phi p (U j1) - Phi p (U i)) / Δx := by
        intro U; unfold robinAdiabaticFlux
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
          U i + (Δt / Δx) * (q_left_of_Phi p h Δx T_amb (Phi p (U i)) - -(Phi p (U j1) - Phi p (U i)) / Δx) =
          (U i + (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (U i)) - lamR * Phi p (U i)) + lamR * Phi p (U j1) := by
        intro U
        have hnd : -(-(Phi p (U j1) - Phi p (U i)) / Δx) = (Phi p (U j1) - Phi p (U i)) / Δx := by
          rw [div_def, div_def, ← neg_mul, neg_neg]
        rw [sub_def, hnd, left_distrib, dt_dx_mul_div_dx hΔx, mul_sub]
        simp only [sub_def]
        rw [add_comm (lamR * Phi p (U j1)) (-(lamR * Phi p (U i))), ← add_assoc, ← add_assoc]
      rw [hrewrite H_tilde, hrewrite H]
      apply add_le_add
      · -- Show H_tilde i + (Δt/Δx) q_L(H_tilde i) - lamR Φ(H_tilde i) ≤ H i + (Δt/Δx) q_L(H i) - lamR Φ(H i)
        rw [← sub_nonneg]
        have hre : (H i + (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i)) - lamR * Phi p (H i)) -
            (H_tilde i + (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i)) - lamR * Phi p (H_tilde i)) =
            (H i - H_tilde i) -
              ((Δt / Δx) * (q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i)) -
                            q_left_of_Phi p h Δx T_amb (Phi p (H i))) +
               lamR * (Phi p (H i) - Phi p (H_tilde i))) := by
          let a1 := H i; let a2 := H_tilde i
          let q1 := (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H i))
          let q2 := (Δt / Δx) * q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i))
          let f1 := lamR * Phi p (H i); let f2 := lamR * Phi p (H_tilde i)
          have h1 : (Δt / Δx) * (q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i)) -
              q_left_of_Phi p h Δx T_amb (Phi p (H i))) = q2 - q1 := mul_sub _ _ _
          have h2 : lamR * (Phi p (H i) - Phi p (H_tilde i)) = f1 - f2 := mul_sub _ _ _
          rw [h1, h2]
          change ((a1 + q1) - f1) - ((a2 + q2) - f2) = (a1 - a2) - ((q2 - q1) + (f1 - f2))
          simp only [sub_def, neg_add, neg_neg]
          rw [add_assoc (a1 + q1) (-f1), ← add_assoc (-f1) (-a2 + -q2) f2,
              add_comm (-f1) (-a2 + -q2), add_assoc (-a2 + -q2) (-f1) f2,
              ← add_assoc (a1 + q1) (-a2 + -q2), add_assoc a1 q1 (-a2 + -q2),
              ← add_assoc q1 (-a2) (-q2), add_comm q1 (-a2),
              add_assoc (-a2) q1 (-q2), ← add_assoc a1 (-a2),
              add_assoc (a1 + -a2) (q1 + -q2) (-f1 + f2), add_comm q1 (-q2)]
        rw [hre, sub_nonneg]
        have hqbound := (robin_flux_lip_and_antitone p hh hΔx T_amb
          (Phi p (H_tilde i)) (Phi p (H i)) (Phi_mono p (hle i))).2
        have hstep1 := mul_le_mul_of_nonneg_left hqbound (le_of_lt (div_pos hΔt hΔx))
        have hstep2 : (Δt / Δx) * (((2 : R) / Δx) * (Phi p (H i) - Phi p (H_tilde i))) =
            (2 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) := by
          rw [← mul_assoc, dt_dx_mul_div_dx hΔx, mul_comm lamR (2 : R)]
        rw [hstep2] at hstep1
        have hsum3 : (Δt / Δx) * (q_left_of_Phi p h Δx T_amb (Phi p (H_tilde i)) -
            q_left_of_Phi p h Δx T_amb (Phi p (H i))) + lamR * (Phi p (H i) - Phi p (H_tilde i)) ≤
            (3 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) := by
          have h3eq : (3 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) =
              (2 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) + lamR * (Phi p (H i) - Phi p (H_tilde i)) := by
            rw [three_eq_two_add_one, right_distrib, one_mul, right_distrib]
          rw [h3eq]
          exact add_le_add_right hstep1 _
        have hlip := Phi_lipschitz p (hle i)
        have h3bound : (3 : R) * lamR * (Phi p (H i) - Phi p (H_tilde i)) ≤ H i - H_tilde i := by
          have h1 := mul_le_mul_of_nonneg_left hlip (mul_nonneg (le_of_lt zero_lt_three) hlam_nn)
          rw [← mul_assoc] at h1
          have h2 := mul_le_mul_of_nonneg_right hc3 (sub_nonneg.mpr (hle i))
          rw [one_mul] at h2
          exact le_trans h1 h2
        exact le_trans hsum3 h3bound
      · exact mul_le_mul_of_nonneg_left (Phi_mono p (hle j1)) hlam_nn
    · by_cases hiN : i.val = N - 1
      · -- Right adiabatic cell (i = N - 1, N ≥ 2): neighbor N-2, self-coefficient is 1 ≤ 3.
        let jm : Fin N := ⟨i.val - 1, by omega⟩
        have hqL : ∀ U : Fin N → R,
            robinAdiabaticFlux p hN h Δx T_amb U i.castSucc = -(Phi p (U i) - Phi p (U jm)) / Δx := by
          intro U; unfold robinAdiabaticFlux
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
            robinAdiabaticFlux p hN h Δx T_amb U i.succ = (0 : R) := by
          intro U; unfold robinAdiabaticFlux
          have hne0 : i.succ.val ≠ 0 := by simp
          have heqN : i.succ.val = N := by simp [hiN]; omega
          rw [dif_neg hne0, dif_pos heqN]
        rw [hqL H_tilde, hqR H_tilde, hqL H, hqR H, sub_zero, sub_zero]
        have hrewrite : ∀ U : Fin N → R,
            U i + (Δt / Δx) * (-(Phi p (U i) - Phi p (U jm)) / Δx) =
            (U i - (1 : R) * lamR * Phi p (U i)) + lamR * Phi p (U jm) := by
          intro U
          rw [dt_dx_mul_div_dx hΔx, neg_sub, mul_sub, one_mul, sub_def, sub_def,
              add_comm (lamR * Phi p (U jm)) _, ← add_assoc]
        rw [hrewrite H_tilde, hrewrite H]
        apply add_le_add
        · exact diag_monotone_step p (le_of_lt zero_lt_one) hlam_nn hc1 (hle i)
        · exact mul_le_mul_of_nonneg_left (Phi_mono p (hle jm)) hlam_nn
      · -- Interior cell (0 < i < N - 1): neighbors i-1 and i+1, self-coefficient is 2 ≤ 3.
        let jm : Fin N := ⟨i.val - 1, by omega⟩
        let jp : Fin N := ⟨i.val + 1, by omega⟩
        have hqL : ∀ U : Fin N → R,
            robinAdiabaticFlux p hN h Δx T_amb U i.castSucc = -(Phi p (U i) - Phi p (U jm)) / Δx := by
          intro U; unfold robinAdiabaticFlux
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
            robinAdiabaticFlux p hN h Δx T_amb U i.succ = -(Phi p (U jp) - Phi p (U i)) / Δx := by
          intro U; unfold robinAdiabaticFlux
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
          rw [hcomm, sub_def, sub_def, add_comm (lamR * Phi p (U jm) + lamR * Phi p (U jp)) _, ← add_assoc]
        rw [hrewrite H_tilde, hrewrite H]
        apply add_le_add
        · exact diag_monotone_step p (le_of_lt zero_lt_two) hlam_nn hc2 (hle i)
        · exact add_le_add
            (mul_le_mul_of_nonneg_left (Phi_mono p (hle jm)) hlam_nn)
            (mul_le_mul_of_nonneg_left (Phi_mono p (hle jp)) hlam_nn)

/-- **Theorem 5.1(ii) (Monotonicity Obstruction — No Recalescence)**:
    Starting from uniform liquid `H^0 ≡ H_init` (`H_init > ρ L`, `T_amb < γ(H_init)`)
    under passive Kirchhoff–Robin cooling and CFL (4.4), BOTH enthalpy `H_i^n` and
    temperature `T_i^n = γ(H_i^n)` are non-increasing at EVERY cell `i` for ALL `n ≥ 0`.
    Consequently, recalescence (`T_i^{n+1} > T_i^n`) is mathematically impossible. -/
theorem theorem_5_1_ii_no_recalescence {N : Nat} (hN : 0 < N) {h Δx Δt : R}
    (hh : (0 : R) < h) (hΔx : (0 : R) < Δx) (hΔt : (0 : R) < Δt)
    (T_amb H_init : R) (hliq : ρL p < H_init) (hcool : T_amb < gamma p H_init)
    (hcfl : α_max p * (Δt / (Δx * Δx)) ≤ (1 : R) / c_max N) :
    let H := robinTrajectory p hN h Δx Δt T_amb (fun _ => H_init)
    (∀ n : Nat, ∀ i : Fin N, H (n + 1) i ≤ H n i) ∧
    (∀ n : Nat, ∀ i : Fin N, gamma p (H (n + 1) i) ≤ gamma p (H n i)) ∧
    (∀ n : Nat, ∀ i : Fin N, ¬ (gamma p (H n i) < gamma p (H (n + 1) i))) := by
  intro H
  have hH_decr : ∀ n : Nat, ∀ i : Fin N, H (n + 1) i ≤ H n i := by
    intro n
    induction n with
    | zero =>
      exact robin_supersolution p hN hh hΔx hΔt T_amb H_init hliq hcool
    | succ k ih =>
      exact robin_order_preserving p hN hh hΔx hΔt T_amb hcfl (H k) (H (k + 1)) ih
  have hT_decr : ∀ n : Nat, ∀ i : Fin N, gamma p (H (n + 1) i) ≤ gamma p (H n i) :=
    fun n i => gamma_mono p (hH_decr n i)
  have hno_rec : ∀ n : Nat, ∀ i : Fin N, ¬ (gamma p (H n i) < gamma p (H (n + 1) i)) :=
    fun n i hlt => not_le_of_lt hlt (hT_decr n i)
  exact ⟨hH_decr, hT_decr, hno_rec⟩

/-- **Necessity of Supersolution Assumption Counterexample**:
    The 2-cell explicit Euler step `S(x_0, x_1) = ((1/4) x_0 + (1/4) x_1, (1/2) x_0 + (3/4) x_1)`
    (for `x' = [[-3, 1], [2, -1]] x`, `δ = 1/4`) is:
    (1) order-preserving (`x ≤ y → S(x) ≤ S(y)`),
    (2) strictly decreases total energy `S_0(x) + S_1(x) < x_0 + x_1` whenever `x_0 > 0`,
    YET from uniform state `(1, 1)`, `S_1(1, 1) = 5/4 > 1` (cell 1 heats up!). -/
theorem counterexample_supersolution_necessary :
    let δ : R := (1 : R) / (4 : R)
    let S0 : R → R → R := fun x0 x1 => x0 + δ * (-(3 : R) * x0 + x1)
    let S1 : R → R → R := fun x0 x1 => x1 + δ * ((2 : R) * x0 - x1)
    (∀ x0 x1 y0 y1 : R, x0 ≤ y0 → x1 ≤ y1 → S0 x0 x1 ≤ S0 y0 y1 ∧ S1 x0 x1 ≤ S1 y0 y1) ∧
    (∀ x0 x1 : R, (0 : R) < x0 → S0 x0 x1 + S1 x0 x1 < x0 + x1) ∧
    ((1 : R) < S1 (1 : R) (1 : R)) := by
  intro δ S0 S1
  have hδ_pos : (0 : R) < δ := div_pos zero_lt_one zero_lt_four
  have h4δ : (4 : R) * δ = (1 : R) := by
    dsimp only [δ]; rw [mul_div_assoc, mul_one, div_self (ne_of_gt zero_lt_four)]
  have h4eq31 : (4 : R) = (3 : R) + (1 : R) := rfl
  have hS0_eq : ∀ x0 x1, S0 x0 x1 = δ * x0 + δ * x1 := by
    intro x0 x1
    dsimp only [S0]
    have h1 : x0 = (4 : R) * δ * x0 := by rw [h4δ, one_mul]
    rw [left_distrib, neg_mul]
    have h34 : (4 : R) * δ * x0 + -(δ * ((3 : R) * x0)) = δ * x0 := by
      have h3c : δ * ((3 : R) * x0) = (3 : R) * δ * x0 := by
        rw [← mul_assoc, mul_comm δ (3 : R)]
      rw [h3c, ← sub_def, ← sub_mul, ← sub_mul, h4eq31, add_comm (3 : R) (1 : R), add_sub_cancel, one_mul]
    calc x0 + (δ * -((3 : R) * x0) + δ * x1)
        = (4 : R) * δ * x0 + (-(δ * ((3 : R) * x0)) + δ * x1) := by rw [← h1, mul_neg]
      _ = ((4 : R) * δ * x0 + -(δ * ((3 : R) * x0))) + δ * x1 := (add_assoc _ _ _).symm
      _ = δ * x0 + δ * x1 := by rw [h34]
  have hS1_eq : ∀ x0 x1, S1 x0 x1 = (2 : R) * δ * x0 + (3 : R) * δ * x1 := by
    intro x0 x1
    dsimp only [S1]
    have h1 : x1 = (4 : R) * δ * x1 := by rw [h4δ, one_mul]
    rw [mul_sub]
    have h2c : δ * ((2 : R) * x0) = (2 : R) * δ * x0 := by
      rw [← mul_assoc, mul_comm δ (2 : R)]
    have h4m1 : (4 : R) * δ * x1 - δ * x1 = (3 : R) * δ * x1 := by
      rw [h4eq31, right_distrib, one_mul, right_distrib, add_sub_cancel]
    calc x1 + (δ * ((2 : R) * x0) - δ * x1)
        = (4 : R) * δ * x1 + ((2 : R) * δ * x0 + -(δ * x1)) := by rw [← h1, h2c, sub_def]
      _ = (2 : R) * δ * x0 + ((4 : R) * δ * x1 - δ * x1) := by
            rw [← add_assoc, add_comm ((4 : R) * δ * x1) ((2 : R) * δ * x0), add_assoc, sub_def]
      _ = (2 : R) * δ * x0 + (3 : R) * δ * x1 := by rw [h4m1]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Order preserving
    intro x0 x1 y0 y1 hx0 hx1
    rw [hS0_eq, hS0_eq, hS1_eq, hS1_eq]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left hx0 (le_of_lt hδ_pos))
                       (mul_le_mul_of_nonneg_left hx1 (le_of_lt hδ_pos))
    · exact add_le_add
        (mul_le_mul_of_nonneg_left hx0 (mul_nonneg (le_of_lt zero_lt_two) (le_of_lt hδ_pos)))
        (mul_le_mul_of_nonneg_left hx1 (mul_nonneg (le_of_lt zero_lt_three) (le_of_lt hδ_pos)))
  · -- (2) Global total energy strictly decreases when x0 > 0
    intro x0 x1 hx0
    have hsum : S0 x0 x1 + S1 x0 x1 = (x0 + x1) - δ * x0 := by
      rw [hS0_eq, hS1_eq]
      have h31 : δ * x0 + (2 : R) * δ * x0 = (3 : R) * δ * x0 := by
        rw [three_eq_two_add_one, right_distrib, one_mul, right_distrib, add_comm]
      have h13 : δ * x1 + (3 : R) * δ * x1 = x1 := by
        calc δ * x1 + (3 : R) * δ * x1
            = ((1 : R) + (3 : R)) * δ * x1 := by rw [right_distrib, one_mul, right_distrib]
          _ = (4 : R) * δ * x1 := by rw [add_comm (1 : R) (3 : R), ← h4eq31]
          _ = x1 := by rw [h4δ, one_mul]
      have h3eq : (3 : R) * δ * x0 = x0 - δ * x0 := by
        have hx0_eq : x0 = (3 : R) * δ * x0 + δ * x0 := by
          calc x0 = (4 : R) * δ * x0 := by rw [h4δ, one_mul]
            _ = ((3 : R) + (1 : R)) * δ * x0 := by rw [h4eq31]
            _ = (3 : R) * δ * x0 + δ * x0 := by rw [right_distrib, one_mul, right_distrib]
        calc (3 : R) * δ * x0
            = ((3 : R) * δ * x0 + δ * x0) - δ * x0 := (add_sub_cancel _ _).symm
          _ = x0 - δ * x0 := by rw [← hx0_eq]
      calc (δ * x0 + δ * x1) + ((2 : R) * δ * x0 + (3 : R) * δ * x1)
          = (δ * x0 + (2 : R) * δ * x0) + (δ * x1 + (3 : R) * δ * x1) := by
              rw [add_assoc, ← add_assoc (δ * x1) ((2 : R) * δ * x0),
                  add_comm (δ * x1) ((2 : R) * δ * x0), add_assoc ((2 : R) * δ * x0), ← add_assoc]
        _ = (x0 - δ * x0) + x1 := by rw [h31, h13, h3eq]
        _ = (x0 + x1) - δ * x0 := by
              rw [sub_def, sub_def, add_assoc, add_comm (-(δ * x0)) x1, ← add_assoc]
    rw [hsum, ← sub_pos]
    have hre : (x0 + x1) - ((x0 + x1) - δ * x0) = δ * x0 := by
      rw [sub_def, sub_def, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add]
    rw [hre]
    exact mul_pos hδ_pos hx0
  · -- (3) Yet S1(1, 1) = 5/4 > 1!
    rw [hS1_eq, mul_one, mul_one]
    have h54 : (2 : R) * δ + (3 : R) * δ = (1 : R) + δ := by
      have h23 : (2 : R) + (3 : R) = (4 : R) + (1 : R) := by
        rw [three_eq_two_add_one, ← add_assoc, four_eq_two_add_two]
      rw [← right_distrib, h23, right_distrib, h4δ, one_mul]
    rw [h54]
    have := add_lt_add_left hδ_pos (1 : R)
    rw [add_zero] at this; exact this

end RobinCooling

end PcmEnthalpy
