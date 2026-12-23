import Quasigroup.QuadDictionary

/-! Majority can be computed with integers. An empty fiber gives the zero bit. A nonempty tie gives one. -/
set_option autoImplicit false
namespace QIso.Fourier.Predictor
open Finset
universe u v w t
variable {G : Type u} [Fintype G] {A : Type v} [DecidableEq A]
  (π : G → A) (u : G → Bool) (a : A)

def countAt (π : G → A) (u : G → Bool) (a : A) :=
  let s := univ.filter (fun x => π x = a)
  decide (0 < s.card ∧ s.card ≤ 2*(s.filter (fun x => u x)).card)

theorem as_fraction :
    value π (bit u) a = ((fibre π a).filter (fun x => u x)).card / ((fibre π a).card:ℝ) := by
  rw [value]
  congr 1
  simp [bit]

theorem count_eq : countAt π u a = rounded π u a := by
  apply Bool.eq_iff_iff.mpr
  simp only [countAt,rounded,decide_eq_true_eq,as_fraction]
  let s := fibre π a
  change (0 < s.card ∧ s.card ≤ 2*(s.filter (fun x => u x)).card) ↔
    1 - ((s.filter (fun x => u x)).card:ℝ)/s.card ≤
      ((s.filter (fun x => u x)).card:ℝ)/s.card
  by_cases e : 0 < s.card
  · have a : 0 < (s.card:ℝ) := Nat.cast_pos.mpr e
    rw [and_iff_right e,sub_le_iff_le_add,← two_mul,← mul_div_assoc,le_div_iff₀ a,one_mul]
    norm_cast
  have h : s.card = 0 := by omega
  simp [h]

end QIso.Fourier.Predictor

