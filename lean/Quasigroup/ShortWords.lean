import Quasigroup.Words
import Quasigroup.WindowSelector

/-!
# Short words presented by a bounded equality test

The value of a word need not exist beyond the specified length. The
only scalar identities used below are sums on a single generator.
The input from the common-chord argument supplies the equality rules.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
variable {A : Type*} {p s : ℕ}

structure Rules (A : Type*) (s : ℕ) where
  same : Multiset A → Multiset A → Prop
  refl : ∀ x, x.card ≤ s → same x x
  symm : ∀ {x y}, x.card ≤ s → y.card ≤ s → same x y → same y x
  trans : ∀ {x y z}, x.card ≤ s → y.card ≤ s → z.card ≤ s →
    same x y → same y z → same x z
  add : ∀ {x y z w}, x.card+z.card ≤ s → y.card+w.card ≤ s → same x y → same z w →
    same (x+z) (y+w)
  cancel : ∀ {x y z}, x.card+z.card ≤ s → y.card+z.card ≤ s →
    same (x+z) (y+z) → same x y

def ofTest [InvolutiveNeg A] (T : Geometry.Test A s) : Rules A s where
  same := T.Same
  refl := T.refl
  symm := fun hx hy e => T.symm e (by omega)
  trans := fun hx hy hz e f => T.trans e f (by omega)
  add := fun hx hy e f => T.add e f (by omega)
  cancel := fun hx hy e => (T.substitute (by omega)).mp e

/-- The empty digit avoids paying for coordinates with coefficient zero. -/
def digit (f : ZMod p → A → A) (a : A) (c : ZMod p) : Multiset A :=
  if c = 0 then 0 else {f c a}

/-- The single-axis identities are local equalities of words of length
at most two. No linear structure on A is postulated. -/
structure Alphabet (R : Rules A s) (p : ℕ) where
  mul : ZMod p → A → A
  one : ∀ a, mul 1 a = a
  zero : ∀ a, R.same {mul 0 a} 0
  add : ∀ a c d, R.same (digit mul a (c+d)) (digit mul a c + digit mul a d)
  distinct : ∀ a b, R.same {a} {b} → a = b

variable {R : Rules A s}
abbrev Form (A : Type*) (p : ℕ) := A → ZMod p
def unit (p : ℕ) (a : A) : Form A p := Pi.single a 1

theorem exponent (x : Form A p) : p • x = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

namespace Alphabet
variable (F : Alphabet R p)

def part (I : Finset A) (x : Form A p) := ∑ i ∈ I, digit F.mul i (x i)

theorem digit_len (a : A) (c : ZMod p) :
    (digit F.mul a c).card = if c = 0 then 0 else 1 := by
  by_cases e : c = 0 <;> simp [digit,e]

theorem part_zero (I : Finset A) : F.part I 0 = 0 := by simp [part,digit]

theorem len_add (I : Finset A) (x y : Form A p) :
    (F.part I (x+y)).card ≤ (F.part I x).card + (F.part I y).card := by
  simp only [part,Multiset.card_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [F.digit_len,F.digit_len,F.digit_len,Pi.add_apply]
  by_cases h : x i = 0
  · simp [h]
  · split_ifs <;> omega

theorem len_neg (I : Finset A) (x : Form A p) :
    (F.part I (-x)).card = (F.part I x).card := by
  simp only [part,Multiset.card_sum,F.digit_len,Pi.neg_apply,neg_eq_zero]

theorem len_scale (I : Finset A) (n : ℕ) (x : Form A p) :
    (F.part I (n • x)).card ≤ (F.part I x).card := by
  simp only [part,Multiset.card_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [F.digit_len,F.digit_len,Pi.smul_apply]
  by_cases h : x i = 0
  · simp [h]
  · split_ifs <;> omega

theorem normalize (I : Finset A) (x y : Form A p)
    (fit : (F.part I x).card + (F.part I y).card ≤ s) :
    R.same (F.part I (x+y)) (F.part I x + F.part I y) := by
  induction I using Finset.induction_on with
  | empty => simpa [part] using R.refl 0 (by simp)
  | @insert a I ha ih =>
    have h (v : Form A p) : F.part (insert a I) v =
        digit F.mul a (v a) + F.part I v := Finset.sum_insert ha
    have hu := (F.len_add (insert a I) x y).trans fit
    rw [h,Multiset.card_add] at hu
    rw [h,h,Multiset.card_add,Multiset.card_add] at fit
    rw [h,h,h,Pi.add_apply,add_add_add_comm (digit _ _ (x a))]
    exact R.add hu (by rw [Multiset.card_add,Multiset.card_add]; omega) (F.add _ _ _) (ih (by omega))

variable [Fintype A]

def encode (x : Form A p) := F.part Finset.univ x

theorem encode_zero : F.encode 0 = 0 := F.part_zero _

theorem combine (x y : Form A p) (fit : (F.encode x).card + (F.encode y).card ≤ s) :
    R.same (F.encode (x+y)) (F.encode x + F.encode y) := F.normalize _ _ _ fit

theorem scaled (a : A) (c : ZMod p) :
    F.encode (Pi.single a c) = digit F.mul a c := by
  unfold encode part
  rw [Finset.sum_eq_single a,Pi.single_eq_same]
  · intro b _ ne
    simp [Pi.single_eq_of_ne ne,digit]
  · simp

theorem scaled_letter (a : A) (c : ZMod p) (hs : 1 ≤ s) :
    R.same {F.mul c a} (F.encode (Pi.single a c)) := by
  rw [F.scaled]
  by_cases e : c = 0
  · simpa [e,digit] using F.zero a
  · simpa [digit,e] using R.refl {F.mul c a} (by simpa using hs)

variable [Fact p.Prime]

theorem encode_unit (a : A) : F.encode (unit p a) = {a} := by
  rw [unit,F.scaled]
  simp [digit,F.one]

def form (w : Multiset A) : Form A p := (w.map (unit p)).sum

theorem length_form (w : Multiset A) : (F.encode (form (p := p) w)).card ≤ w.card := by
  induction w using Multiset.induction_on with
  | empty => simp [form,F.encode_zero]
  | @cons a w ih =>
    rw [Multiset.card_cons,form,Multiset.map_cons,Multiset.sum_cons]
    have h : (F.encode (unit p a + form w)).card ≤
        (F.encode (unit p a)).card + (F.encode (form w)).card := F.len_add _ _ _
    rw [F.encode_unit,Multiset.card_singleton,add_comm 1] at h
    exact h.trans (Nat.add_le_add_right ih 1)

theorem representation (w : Multiset A) (fit : w.card ≤ s) :
    R.same (F.encode (form (p := p) w)) w := by
  induction w using Multiset.induction_on with
  | empty => simpa [form,F.encode_zero] using R.refl 0 (by simp)
  | @cons a w ih =>
    have l := F.length_form w
    rw [Multiset.card_cons] at fit
    have h := F.combine (unit p a) (form w) (by rw [F.encode_unit,Multiset.card_singleton]; omega)
    rw [F.encode_unit] at h
    have he : R.same ({a} + F.encode (form w)) ({a}+w) :=
      R.add (by simp only [Multiset.card_singleton]; omega)
        (by simp only [Multiset.card_singleton]; omega) (R.refl _ (by simp; omega)) (ih (by omega))
    apply R.trans (y := {a} + F.encode (form w)) ((F.length_form _).trans (by rw [Multiset.card_cons]; omega))
      (by rw [Multiset.card_add,Multiset.card_singleton]; omega) (by rw [Multiset.card_cons]; omega)
    · simpa only [form,Multiset.map_cons,Multiset.sum_cons] using h
    · simpa only [Multiset.singleton_add] using he

end Alphabet
end QIso.Words
