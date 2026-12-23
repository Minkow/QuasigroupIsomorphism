import Quasigroup.FourTerms
import Quasigroup.ShortWords

/-! The input arithmetic for the selection theorem. Equality is the
cycle test. Apart from the charts, only prime-field multiples on
individual directions and enough independent letters are required. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.Atlas
open Words
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {p s : ℕ}

structure Axes (P : Atlas A) (p : ℕ) where
  mul : ZMod p → A → A
  one : ∀ v, mul 1 v = v
  zero : ∀ v, mul 0 v = 0
  add : ∀ a b v, P.plus (mul a v) (mul b v) (mul (a+b) v)

variable (room : P.Room s) (hs : 2 ≤ s)
def rules := ofTest (toTest room (show 0 < s by omega))

theorem zero_letter : (rules room hs).same {0} 0 := by
  change P.Z ({0} + opp 0)
  rw [opp_zero,add_zero]
  exact (test_one room (by omega) 0).mpr rfl

theorem letter_sum {v w t : A} (e : P.plus v w t) :
    (rules room hs).same {t} ({v}+{w}) := by
  let C := P.get _ (six v w t 0 (-t) (-0))
  let R := rules room hs
  have h : R.same ({v}+{w}) ({t}+{0}) := by
    apply (pair_eq room (by omega) C (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)).mpr
    rw [C.zero,add_zero]
    exact C.sum v (by simp) w (by simp) t (by simp) e
  have ht : R.same ({t}+{0}) {t} := by
    have a := R.add (x := {t}) (y := {t}) (by simp; omega) (by simp; omega)
      (R.refl _ (by simp; omega)) (zero_letter room hs)
    rwa [add_zero] at a
  exact R.symm (by simp; omega) (by simp; omega)
    (R.trans (by simp; omega) (by simp; omega) (by simp; omega) h ht)

theorem zero_digit (F : Axes P p) (v : A) (a : ZMod p) :
    (rules room hs).same (digit F.mul v a) {F.mul a v} := by
  by_cases h : a = 0
  · simp only [digit,h,if_true,F.zero]
    exact (rules room hs).symm (by simp; omega) (by simp) (zero_letter room hs)
  simp only [digit,if_neg h]
  exact (rules room hs).refl _ (by simp; omega)

def alphabet (F : Axes P p) : Words.Alphabet (rules room hs) p where
  mul := F.mul
  one := F.one
  zero v := by rw [F.zero]; exact zero_letter room hs
  distinct a b h := (test_two room (by omega) a b).mp h
  add v a b := by
    let R := rules room hs
    have len (c) : (digit F.mul v c).card ≤ 1 := by
      by_cases h : c = 0 <;> simp [digit,h]
    have left := len a
    have right := len b
    have sum := len (a+b)
    have h := R.add (by omega) (by simp; omega)
      (zero_digit room hs F v a) (zero_digit room hs F v b)
    have e := R.trans (by omega) (by simp; omega) (by simp; omega)
      (zero_digit room hs F v (a+b)) (letter_sum room hs (F.add a b v))
    exact R.trans (by omega) (by simp; omega) (by rw [Multiset.card_add]; omega)
      e (R.symm (by rw [Multiset.card_add]; omega) (by simp; omega) h)

end QIso.Geometry.Atlas
