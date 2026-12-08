/-!
# Linearly Ordered Field Abstraction & Finite Sums

Self-contained zero-dependency formalization of linearly ordered fields `R`,
finite sums over `Fin N`, discrete telescoping identities, and an explicit
constructive instance on `Rat` (proving consistency of the axioms with zero
extra axioms).
-/

namespace PcmEnthalpy

/-- Standard axioms of a linearly ordered field (satisfied by `ℝ` and `ℚ`). -/
class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  decLe : DecidableRel le
  decLt : DecidableRel lt
  decEq : DecidableEq R
  -- Field axioms
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  -- Linear order axioms
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  -- Order compatibility with field operations
  zero_lt_one : lt zero one
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)

section NotationAndInstances

variable {R : Type} [F : OrderedField R]

instance : Zero R := ⟨F.zero⟩
instance : One R := ⟨F.one⟩
instance : Add R := ⟨F.add⟩
instance : Neg R := ⟨F.neg⟩
instance : Sub R := ⟨fun a b => F.add a (F.neg b)⟩
instance : Mul R := ⟨F.mul⟩
instance : Div R := ⟨fun a b => F.mul a (F.inv b)⟩
instance : LE R := ⟨F.le⟩
instance : LT R := ⟨F.lt⟩
instance : DecidableRel (α := R) (· ≤ ·) := F.decLe
instance : DecidableRel (α := R) (· < ·) := F.decLt
instance : DecidableEq R := F.decEq

def ofNatR : Nat → R
  | 0 => F.zero
  | 1 => F.one
  | n + 1 => ofNatR n + F.one

instance (n : Nat) : OfNat R n := ⟨ofNatR n⟩

/-- Maximum, minimum, and absolute value in any linearly ordered field. -/
def rmax (a b : R) : R := if a ≤ b then b else a
def rmin (a b : R) : R := if a ≤ b then a else b
def rabs (a : R) : R := if (0 : R) ≤ a then a else -a

end NotationAndInstances

section FieldLemmas

variable {R : Type} [F : OrderedField R]

theorem zero_def : (0 : R) = F.zero := rfl
theorem one_def : (1 : R) = F.one := rfl
theorem sub_def (a b : R) : a - b = a + (-b) := rfl
theorem div_def (a b : R) : a / b = a * F.inv b := rfl

theorem add_comm (a b : R) : a + b = b + a := F.add_comm a b
theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem zero_add (a : R) : (0 : R) + a = a := F.zero_add a
theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]
theorem add_left_neg (a : R) : -a + a = (0 : R) := F.add_left_neg a
theorem add_right_neg (a : R) : a + (-a) = (0 : R) := by rw [add_comm, add_left_neg]
theorem sub_self (a : R) : a - a = (0 : R) := add_right_neg a

theorem mul_comm (a b : R) : a * b = b * a := F.mul_comm a b
theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem one_mul (a : R) : (1 : R) * a = a := F.one_mul a
theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, add_comm c b]
  exact h

theorem neg_zero : -(0 : R) = (0 : R) := by
  apply add_left_cancel (a := (0 : R))
  rw [add_right_neg, add_zero]

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_right_neg, add_left_neg]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_right_neg]
  symm
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
    _ = (0 : R) + (0 : R) := by rw [add_right_neg, add_right_neg]
    _ = (0 : R) := zero_add 0

theorem sub_zero (a : R) : a - (0 : R) = a := by
  rw [sub_def, neg_zero, add_zero]

theorem zero_sub (a : R) : (0 : R) - a = -a := by
  rw [sub_def, zero_add]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_def, neg_add, neg_neg, add_comm, sub_def]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_def, add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_def, add_assoc, add_right_neg, add_zero]

theorem sub_add_sub_cancel (a b c : R) : (a - b) + (b - c) = a - c := by
  rw [sub_def, sub_def, sub_def, add_assoc, ← add_assoc (-b) b (-c), add_left_neg, zero_add]

theorem mul_zero (a : R) : a * (0 : R) = (0 : R) := by
  apply add_left_cancel (a := a * (0 : R))
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : R) : (0 : R) * a = (0 : R) := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_def, left_distrib, mul_neg, sub_def]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_def, right_distrib, neg_mul, sub_def]

theorem mul_inv_cancel {a : R} (ha : a ≠ (0 : R)) : a * F.inv a = (1 : R) :=
  F.mul_inv_cancel a ha

theorem inv_mul_cancel {a : R} (ha : a ≠ (0 : R)) : F.inv a * a = (1 : R) := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem div_self {a : R} (ha : a ≠ (0 : R)) : a / a = (1 : R) := mul_inv_cancel ha

theorem mul_div_cancel {a b : R} (hb : b ≠ (0 : R)) : (a * b) / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ (0 : R)) : (a / b) * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_assoc (a b c : R) : a * (b / c) = (a * b) / c := by
  rw [div_def, div_def, mul_assoc]

theorem add_div (a b c : R) : (a + b) / c = a / c + b / c := by
  rw [div_def, right_distrib, div_def, div_def]

theorem sub_div (a b c : R) : (a - b) / c = a / c - b / c := by
  rw [div_def, sub_mul, div_def, div_def]

theorem div_div (a b c : R) (hb : b ≠ (0 : R)) (hc : c ≠ (0 : R)) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ (0 : R) := by
    intro h
    have h1 : F.inv b * (b * c) = (0 : R) := by rw [h, mul_zero]
    rw [← mul_assoc, inv_mul_cancel hb, one_mul] at h1
    exact hc h1
  have hinv : F.inv b * F.inv c = F.inv (b * c) := by
    have hmul : (b * c) * (F.inv b * F.inv c) = (1 : R) := by
      calc (b * c) * (F.inv b * F.inv c)
          = (b * F.inv b) * (c * F.inv c) := by
              rw [mul_assoc, ← mul_assoc c (F.inv b), mul_comm c (F.inv b), mul_assoc (F.inv b) c, ← mul_assoc]
        _ = (1 : R) * (1 : R) := by rw [mul_inv_cancel hb, mul_inv_cancel hc]
        _ = (1 : R) := one_mul 1
    calc F.inv b * F.inv c
        = (1 : R) * (F.inv b * F.inv c) := (one_mul _).symm
      _ = (F.inv (b * c) * (b * c)) * (F.inv b * F.inv c) := by rw [inv_mul_cancel hbc]
      _ = F.inv (b * c) * ((b * c) * (F.inv b * F.inv c)) := mul_assoc _ _ _
      _ = F.inv (b * c) * (1 : R) := by rw [hmul]
      _ = F.inv (b * c) := mul_one _
  rw [div_def, div_def, div_def, mul_assoc, hinv]

-- Order lemmas
theorem le_refl (a : R) : a ≤ a := F.le_refl a
theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := F.lt_iff_le_not_le a b
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1
theorem not_le_of_lt {a b : R} (h : a < b) : ¬ b ≤ a := (lt_iff_le_not_le.mp h).2
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt h (le_refl a)
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_not_le {a b : R} (h : ¬ a ≤ b) : b < a := by
  rw [lt_iff_le_not_le]
  cases le_total a b with
  | inl hab => exact absurd hab h
  | inr hba => exact ⟨hba, h⟩

theorem le_of_not_lt {a b : R} (h : ¬ a < b) : b ≤ a := by
  cases le_total b a with
  | inl hba => exact hba
  | inr hab =>
    by_cases hba : b ≤ a
    · exact hba
    · exact absurd (lt_of_not_le hba) h

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans h1 (le_of_lt h2), fun hca => not_le_of_lt h2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt h1) h2, fun hca => not_le_of_lt h1 (le_trans h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  F.add_le_add_left a b c h

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add_left (le_of_lt h) c, fun hle => ?_⟩
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_nonneg {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_right_neg] at h1
    exact h1

theorem sub_pos {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [add_right_neg] at h1
    exact h1

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    have := add_le_add_left (add_le_add_right h2 (-c)) (-d)
    rw [← add_assoc, add_left_neg, zero_add, add_comm c (-c), add_left_neg, add_zero] at this
    exact this
  exact add_le_add h1 hneg

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have := sub_le_sub (le_refl (0 : R)) h
  rw [zero_sub, zero_sub] at this
  exact this

theorem neg_nonneg {a : R} : (0 : R) ≤ -a ↔ a ≤ (0 : R) := by
  constructor
  · intro h
    have := neg_le_neg h
    rw [neg_neg, neg_zero] at this
    exact this
  · intro h
    have := neg_le_neg h
    rw [neg_zero] at this
    exact this

theorem neg_pos {a : R} : (0 : R) < -a ↔ a < (0 : R) := by
  rw [← zero_sub, sub_pos]

theorem mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b :=
  F.mul_nonneg a b ha hb

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), fun hle => ?_⟩
  have hzero : a * b = (0 : R) := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  have hb0 : b = (0 : R) := by
    have h1 : F.inv a * (a * b) = (0 : R) := by rw [hzero, mul_zero]
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at h1
    exact h1
  exact ne_of_gt hb hb0

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) :
    c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) :
    c * a < c * b := by
  rw [← sub_pos, ← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem zero_lt_one : (0 : R) < (1 : R) := F.zero_lt_one
theorem zero_le_one : (0 : R) ≤ (1 : R) := le_of_lt zero_lt_one

theorem two_eq_one_add_one : (2 : R) = (1 : R) + (1 : R) := rfl
theorem three_eq_two_add_one : (3 : R) = (2 : R) + (1 : R) := rfl
theorem four_eq_two_add_two : (4 : R) = (2 : R) + (2 : R) := by
  change ((1 : R) + (1 : R) + (1 : R)) + (1 : R) = ((1 : R) + (1 : R)) + ((1 : R) + (1 : R))
  rw [add_assoc]

theorem zero_lt_two : (0 : R) < (2 : R) := by
  rw [two_eq_one_add_one]
  have h := add_lt_add (zero_lt_one (R := R)) (zero_lt_one (R := R))
  rw [zero_add] at h; exact h

theorem zero_lt_three : (0 : R) < (3 : R) := by
  rw [three_eq_two_add_one]
  have h := add_lt_add (zero_lt_two (R := R)) (zero_lt_one (R := R))
  rw [zero_add] at h; exact h

theorem zero_lt_four : (0 : R) < (4 : R) := by
  rw [four_eq_two_add_two]
  have h := add_lt_add (zero_lt_two (R := R)) (zero_lt_two (R := R))
  rw [zero_add] at h; exact h

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < F.inv a := by
  refine Classical.byContradiction fun h => ?_
  have hle : F.inv a ≤ (0 : R) := le_of_not_lt h
  have hneg : (0 : R) ≤ -F.inv a := neg_nonneg.mpr hle
  have hprod : (0 : R) ≤ a * (-F.inv a) := mul_nonneg (le_of_lt ha) hneg
  rw [mul_neg, mul_inv_cancel (ne_of_gt ha)] at hprod
  have h1le0 : (1 : R) ≤ (0 : R) := neg_nonneg.mp hprod
  exact not_le_of_lt zero_lt_one h1le0

theorem div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem le_div_iff {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_le_iff {a b c : R} (hc : (0 : R) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) :
    a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have := add_le_add ha hb; rw [zero_add] at this; exact this

theorem add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have := add_lt_add ha hb; rw [zero_add] at this; exact this

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) :
    (0 : R) < a + b := by
  have h1 := add_lt_add_right ha b
  rw [zero_add] at h1
  exact lt_of_le_of_lt hb h1

-- rmax, rmin, rabs lemmas
theorem le_rmax_left (a b : R) : a ≤ rmax a b := by
  unfold rmax; split
  · assumption
  · exact le_refl a

theorem le_rmax_right (a b : R) : b ≤ rmax a b := by
  unfold rmax; split
  · exact le_refl b
  · next h => exact le_of_lt (lt_of_not_le h)

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; split
  · exact le_refl a
  · next h => exact le_of_lt (lt_of_not_le h)

theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; split
  · assumption
  · exact le_refl b

theorem rmax_sub_rmin_eq_rabs (a b : R) : rmax a b - rmin a b = rabs (a - b) := by
  unfold rmax rmin rabs
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h]
    by_cases h0 : (0 : R) ≤ a - b
    · have hab : b ≤ a := sub_nonneg.mp h0
      have heq : a = b := le_antisymm h hab
      subst heq; rw [if_pos h0]
    · rw [if_neg h0, neg_sub]
  · rw [if_neg h, if_neg h]
    have hba : b ≤ a := le_of_lt (lt_of_not_le h)
    have h0 : (0 : R) ≤ a - b := sub_nonneg.mpr hba
    rw [if_pos h0]

theorem rabs_sub_le_of_le_of_le {a b u v : R}
    (hva : v ≤ a) (hau : a ≤ u) (hvb : v ≤ b) (hbu : b ≤ u) :
    rabs (a - b) ≤ u - v := by
  unfold rabs
  split
  · exact sub_le_sub hau hvb
  · rw [neg_sub]; exact sub_le_sub hbu hva

theorem rabs_nonneg (a : R) : (0 : R) ≤ rabs a := by
  unfold rabs; split
  · assumption
  · next h => exact neg_nonneg.mpr (le_of_lt (lt_of_not_le h))

theorem rabs_of_nonneg {a : R} (ha : (0 : R) ≤ a) : rabs a = a := by
  unfold rabs; rw [if_pos ha]

theorem rabs_of_nonpos {a : R} (ha : a ≤ (0 : R)) : rabs a = -a := by
  unfold rabs
  by_cases h0 : (0 : R) ≤ a
  · have : a = (0 : R) := le_antisymm ha h0
    subst this; rw [if_pos h0, neg_zero]
  · rw [if_neg h0]

end FieldLemmas

section FiniteSums

variable {R : Type} [F : OrderedField R]

/-- Finite sum `∑_{i=0}^{n-1} f(i)` over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => (0 : R)
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero (f : Fin 0 → R) : finSum f = (0 : R) := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = finSum (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum_zero, add_zero]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum (fun i => f i.castSucc) + finSum (fun i => g i.castSucc)) +
           (f (Fin.last k) + g (Fin.last k))
        = (finSum (fun i => f i.castSucc) + f (Fin.last k)) +
          (finSum (fun i => g i.castSucc) + g (Fin.last k)) := by
            rw [add_assoc, ← add_assoc (finSum (fun i => g i.castSucc)) (f (Fin.last k)),
                add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last k)),
                add_assoc (f (Fin.last k)), ← add_assoc]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp only [finSum_zero, sub_self]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [sub_def, sub_def, sub_def, neg_add]
    calc (finSum (fun i => f i.castSucc) + -finSum (fun i => g i.castSucc)) +
           (f (Fin.last k) + -g (Fin.last k))
        = (finSum (fun i => f i.castSucc) + f (Fin.last k)) +
          (-finSum (fun i => g i.castSucc) + -g (Fin.last k)) := by
            rw [add_assoc, ← add_assoc (-finSum (fun i => g i.castSucc)) (f (Fin.last k)),
                add_comm (-finSum (fun i => g i.castSucc)) (f (Fin.last k)),
                add_assoc (f (Fin.last k)), ← add_assoc]

theorem finSum_const_mul {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum_zero, mul_zero]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), ← left_distrib]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSum_succ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

/-- Exact discrete telescoping identity for finite-volume fluxes across `n` cells:
    `∑_{i=0}^{n-1} (q_i - q_{i+1}) = q_0 - q_n`. -/
theorem finSum_telescoping {n : Nat} (q : Fin (n + 1) → R) :
    finSum (fun i : Fin n => q i.castSucc - q i.succ) = q ⟨0, Nat.zero_lt_succ n⟩ - q (Fin.last n) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
    rw [h0, sub_self]
  | succ k ih =>
    rw [finSum_succ]
    have hstep := ih (fun j : Fin (k + 1) => q j.castSucc)
    have hcast : ∀ i : Fin k, q i.castSucc.castSucc - q i.castSucc.succ =
        q i.castSucc.castSucc - q i.succ.castSucc := fun _ => rfl
    rw [finSum_congr hcast, hstep]
    have hlast : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
    have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by
      ext; simp [Fin.last]
    rw [hlast_succ]
    exact sub_add_sub_cancel (q ⟨0, Nat.zero_lt_succ (k + 1)⟩) (q (Fin.last k).castSucc) (q (Fin.last (k + 1)))

/-- Finite sum over `Nat` steps `0, ..., m-1`. -/
def natSum : Nat → (Nat → R) → R
  | 0, _ => (0 : R)
  | m + 1, f => natSum m f + f m

theorem natSum_telescoping (m : Nat) (A : Nat → R) :
    natSum m (fun n => A (n + 1) - A n) = A m - A 0 := by
  induction m with
  | zero => simp [natSum, sub_self]
  | succ k ih =>
    simp only [natSum]
    rw [ih, add_comm, sub_add_sub_cancel]

theorem natSum_congr {m : Nat} {f g : Nat → R} (h : ∀ n, n < m → f n = g n) :
    natSum m f = natSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun n hn => h n (Nat.lt_succ_of_lt hn)), h k (Nat.lt_succ_self k)]

theorem natSum_sub (m : Nat) (f g : Nat → R) :
    natSum m (fun n => f n - g n) = natSum m f - natSum m g := by
  induction m with
  | zero => simp [natSum, sub_self]
  | succ k ih =>
    simp only [natSum]
    rw [ih, sub_def, sub_def, sub_def, neg_add]
    calc (natSum k f + -natSum k g) + (f k + -g k)
        = (natSum k f + f k) + (-natSum k g + -g k) := by
            rw [add_assoc, ← add_assoc (-natSum k g) (f k),
                add_comm (-natSum k g) (f k), add_assoc (f k), ← add_assoc]

end FiniteSums

end PcmEnthalpy
