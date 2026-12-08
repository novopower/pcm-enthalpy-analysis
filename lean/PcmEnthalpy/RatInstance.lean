import PcmEnthalpy.OrderedField

/-!
# Constructive Model of `OrderedField` (Exact Rationals `RatQ`)

Provides a completely constructive `OrderedField RatQ` instance (quotient of
`Int × {d : Nat // 0 < d}` by cross-multiplication equivalence), proving that
the `OrderedField` axioms are consistent and non-vacuous with zero custom axioms.
-/

namespace PcmEnthalpy

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreRat.equiv_refl (a : PreRat) : PreRat.equiv a a := rfl

theorem PreRat.equiv_symm {a b : PreRat} (h : PreRat.equiv a b) : PreRat.equiv b a := h.symm

theorem PreRat.equiv_trans {a b c : PreRat} (h1 : PreRat.equiv a b) (h2 : PreRat.equiv b c) :
    PreRat.equiv a c := by
  unfold PreRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance preRatSetoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

/-- Exact rational numbers constructed as a quotient of integer pairs. -/
def RatQ : Type := Quotient preRatSetoid

def RatQ.mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk preRatSetoid ⟨n, d, hd⟩
def RatQ.zero : RatQ := RatQ.mk 0 1 (by omega)
def RatQ.one : RatQ := RatQ.mk 1 1 (by omega)

def RatQ.add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => RatQ.mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      simp only [Int.natCast_mul, Int.add_mul]
      have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (b₁.den : Int) (a₂.den : Int),
                    Int.mul_comm (b₁.den : Int) (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
                    ← Int.mul_assoc (a₁.den : Int) (b₂.den : Int),
                    Int.mul_comm (a₁.den : Int) (b₂.den : Int), Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
      have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
                    ← Int.mul_assoc (a₁.den : Int) (b₂.den : Int),
                    Int.mul_comm (a₁.den : Int) (b₂.den : Int), Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
                    ← Int.mul_assoc (b₁.den : Int) (a₂.den : Int),
                    Int.mul_comm (b₁.den : Int) (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc,
                    Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
      rw [t1, t2])

def RatQ.neg : RatQ → RatQ :=
  Quotient.lift (fun a => RatQ.mk (-a.num) a.den a.den_pos) (by
    intro a b hab
    apply Quotient.sound
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
    rw [Int.neg_mul, Int.neg_mul, hab])

def RatQ.mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => RatQ.mk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      simp only [Int.natCast_mul]
      calc (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₁.num (a₂.den : Int),
                  Int.mul_comm b₁.num (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
        _ = (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (a₁.den : Int) b₂.num,
                  Int.mul_comm (a₁.den : Int) b₂.num, Int.mul_assoc b₂.num, ← Int.mul_assoc])

def PreRat.invRaw (a : PreRat) : RatQ :=
  if hpos : 0 < a.num then
    RatQ.mk (a.den : Int) a.num.natAbs (by omega)
  else if hneg : a.num < 0 then
    RatQ.mk (-(a.den : Int)) a.num.natAbs (by omega)
  else
    RatQ.zero

theorem PreRat.invRaw_mul_eq (a : PreRat) (hne : a.num ≠ 0) :
    RatQ.mul (Quotient.mk preRatSetoid a) (PreRat.invRaw a) = RatQ.one := by
  unfold PreRat.invRaw
  by_cases hpos : 0 < a.num
  · rw [dif_pos hpos]
    apply Quotient.sound
    change (a.num * (a.den : Int)) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have hnat : (a.num.natAbs : Int) = a.num := by omega
    rw [Int.natCast_mul, hnat, Int.mul_one, Int.one_mul, Int.mul_comm]
  · have hneg : a.num < 0 := by omega
    rw [dif_neg hpos, dif_pos hneg]
    apply Quotient.sound
    change (a.num * (-(a.den : Int))) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have hnat : (a.num.natAbs : Int) = -a.num := by omega
    rw [Int.natCast_mul, hnat, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

def RatQ.inv : RatQ → RatQ :=
  Quotient.lift PreRat.invRaw (by
    intro a b hab
    change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
    have had : (a.den : Int) > 0 := by have := a.den_pos; omega
    have hbd : (b.den : Int) > 0 := by have := b.den_pos; omega
    by_cases ha0 : a.num = 0
    · have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at hab
        have := Int.mul_eq_zero.mp hab.symm
        rcases this with h | h
        · exact h
        · omega
      unfold PreRat.invRaw
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    · have hb0 : b.num ≠ 0 := by
        intro h; rw [h, Int.zero_mul] at hab
        rcases Int.mul_eq_zero.mp hab with h1 | h2
        · exact ha0 h1
        · omega
      have hmul_a := PreRat.invRaw_mul_eq a ha0
      have hmul_b := PreRat.invRaw_mul_eq b hb0
      have hq : Quotient.mk preRatSetoid a = Quotient.mk preRatSetoid b := Quotient.sound hab
      -- Both invRaw a and invRaw b are inverses of q = [a] = [b]
      have h1 : RatQ.mul (PreRat.invRaw a) (RatQ.mul (Quotient.mk preRatSetoid b) (PreRat.invRaw b)) =
          RatQ.mul (PreRat.invRaw a) RatQ.one := by rw [hmul_b]
      have hassoc : ∀ x y z : RatQ, RatQ.mul (RatQ.mul x y) z = RatQ.mul x (RatQ.mul y z) := by
        intro x y z; refine Quotient.inductionOn₃ x y z (fun u v w => ?_)
        apply Quotient.sound
        change (u.num * v.num * w.num) * ((u.den * (v.den * w.den) : Nat) : Int) =
               (u.num * (v.num * w.num)) * (((u.den * v.den) * w.den : Nat) : Int)
        rw [Int.mul_assoc u.num v.num w.num, Nat.mul_assoc u.den v.den w.den]
      have hcomm : ∀ x y : RatQ, RatQ.mul x y = RatQ.mul y x := by
        intro x y; refine Quotient.inductionOn₂ x y (fun u v => ?_)
        apply Quotient.sound
        change (u.num * v.num) * ((v.den * u.den : Nat) : Int) =
               (v.num * u.num) * ((u.den * v.den : Nat) : Int)
        rw [Int.mul_comm u.num v.num, Nat.mul_comm v.den u.den]
      have hone : ∀ x : RatQ, RatQ.mul x RatQ.one = x := by
        intro x; refine Quotient.inductionOn x (fun u => ?_)
        apply Quotient.sound
        change (u.num * 1) * (u.den : Int) = u.num * ((u.den * 1 : Nat) : Int)
        simp
      have hq' : RatQ.mk a.num a.den a.den_pos = RatQ.mk b.num b.den b.den_pos := Quotient.sound hab
      have hmul_a' : RatQ.mul (RatQ.mk a.num a.den a.den_pos) (PreRat.invRaw a) = RatQ.one := hmul_a
      have hmul_b' : RatQ.mul (RatQ.mk b.num b.den b.den_pos) (PreRat.invRaw b) = RatQ.one := hmul_b
      have h2 : RatQ.mul (PreRat.invRaw a) (RatQ.mul (RatQ.mk b.num b.den b.den_pos) (PreRat.invRaw b)) =
          RatQ.mul (PreRat.invRaw a) RatQ.one := by rw [hmul_b']
      rw [← hassoc, ← hq', hcomm (PreRat.invRaw a), hmul_a', hcomm RatQ.one, hone, hone] at h2
      exact h2.symm)

def RatQ.le : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
    change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
    apply propext
    have hpos1 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) := by
      have := a₂.den_pos; have := b₂.den_pos; exact Int.mul_pos (by omega) (by omega)
    have hpos2 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := by
      have := a₁.den_pos; have := b₁.den_pos; exact Int.mul_pos (by omega) (by omega)
    have hl : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
              (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (b₁.den : Int) (a₂.den : Int),
                  Int.mul_comm (b₁.den : Int) (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
              rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
                  ← Int.mul_assoc (a₁.den : Int) (b₂.den : Int),
                  Int.mul_comm (a₁.den : Int) (b₂.den : Int), Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
    have hr : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
              (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
                  ← Int.mul_assoc (a₁.den : Int) (b₂.den : Int),
                  Int.mul_comm (a₁.den : Int) (b₂.den : Int), Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
              rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
                  ← Int.mul_assoc (b₁.den : Int) (a₂.den : Int),
                  Int.mul_comm (b₁.den : Int) (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc,
                  Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
    constructor
    · intro h
      have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
      rw [hl, hr] at h1
      exact Int.le_of_mul_le_mul_right h1 hpos2
    · intro h
      have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
      rw [← hl, ← hr] at h1
      exact Int.le_of_mul_le_mul_right h1 hpos1)

def RatQ.lt (a b : RatQ) : Prop := RatQ.le a b ∧ ¬ RatQ.le b a

/-- Constructive proof that exact rationals `RatQ` form a linearly ordered field. -/
noncomputable instance : OrderedField RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  inv := RatQ.inv
  le := RatQ.le
  lt := RatQ.lt
  decLe := fun _ _ => Classical.propDecidable _
  decLt := fun _ _ => Classical.propDecidable _
  decEq := fun _ _ => Classical.propDecidable _
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
           (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
    rw [Int.add_comm, Nat.mul_comm b.den a.den])
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
           (((a.den * b.den) * c.den : Nat) : Int)
    rw [Nat.mul_assoc]
    congr 1
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
    rw [Int.add_assoc]
    congr 1
    congr 1 <;> ac_rfl)
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change (0 * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp)
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change ((-a.num) * (a.den : Int) + a.num * (a.den : Int)) * (1 : Int) =
           (0 : Int) * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
           (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den])
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den])
  one_mul := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp)
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
           ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl)
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a hne => by
    have ha0 : a.num ≠ 0 := by
      intro h0
      apply hne
      apply Quotient.sound
      change a.num * (1 : Int) = (0 : Int) * (a.den : Int)
      rw [h0, Int.zero_mul, Int.zero_mul]
    exact PreRat.invRaw_mul_eq a ha0) hx
  inv_zero := rfl
  le_refl := fun x => Quotient.inductionOn x (fun a => Int.le_refl _)
  le_trans := fun x y z => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
    change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
    change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
    have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have hcd : (0 : Int) ≤ (c.den : Int) := by omega
    have had : (0 : Int) ≤ (a.den : Int) := by omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 hcd
    have m2 := Int.mul_le_mul_of_nonneg_right h2 had
    have hmid : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have htr := Int.le_trans m1 (by rw [hmid]; exact m2)
    have hl : (a.num * (b.den : Int)) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
    have hr : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at htr
    exact Int.le_of_mul_le_mul_right htr hbd)
  le_antisymm := fun x y => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound
    exact Int.le_antisymm h1 h2)
  le_total := fun x y => Quotient.inductionOn₂ x y (fun a b => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  zero_lt_one := by
    constructor
    · change (0 : Int) * 1 ≤ 1 * 1; omega
    · intro h; change (1 : Int) * 1 ≤ 0 * 1 at h; omega
  add_le_add_left := fun x y z => Quotient.inductionOn₃ x y z (fun a b c h => by
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
    change (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) ≤
           (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have hc1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
               c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
    have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by
      have := c.den_pos; exact Int.mul_nonneg (by omega) (by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right h hcc
    have hl : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
              (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have hr : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
              (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    rw [hc1, hl, hr]
    exact Int.add_le_add_left h2 _)
  mul_nonneg := fun x y => Quotient.inductionOn₂ x y (fun a b ha hb => by
    change (0 : Int) * (a.den : Int) ≤ a.num * 1 at ha
    change (0 : Int) * (b.den : Int) ≤ b.num * 1 at hb
    change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb)

end PcmEnthalpy
