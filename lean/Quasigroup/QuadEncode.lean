import Quasigroup.QuadPairs
import Quasigroup.Correlation

/-! Every complex phase with allowed polarization has a unique scalar table once the diagonal test passes. All tables for one polarization are obtained by linear shifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable (M : AddSubgroup (Form G)) {w : Pair n G}

def Represented (n : ℕ) [NeZero n] (M : AddSubgroup (Form G)) :=
  ∀ t : Phase G, t.B ∈ M → ∃ q : G → ZMod n, ∀ x, primitive n (q x) = t.q x

omit [Fintype G] in
theorem fits_of {t : Phase G} {q : G → ZMod n} (h : ∀ x, primitive n (q x) = t.q x) :
    Fits (q,t.B) := by
  intro x y
  change (primitive n) (q (x+y)-q x-q y) = t.B y x
  have z (x) : t.q x ≠ 0 := norm_ne_zero_iff.mp (by rw [t.unit]; exact one_ne_zero)
  rw [AddChar.map_sub_eq_div,AddChar.map_sub_eq_div,h,h,h,t.polar]
  rw [div_eq_iff (z y),div_eq_iff (z x)]
  ring

theorem shift_table [Module (ZMod n) G] (v : Fits w) (t : Phase G) (eq : t.B = w.2) :
    ∃ χ : Dual G, ∀ x, primitive n (w.1 x + row n χ x) = t.q x := by
  let q := v.phase
  let χ := (t.divide q).linear (show t.B - w.2 = 0 from sub_eq_zero.mpr eq)
  refine ⟨χ,fun x => ?_⟩
  rw [AddChar.map_add_eq_mul,eval_row]
  change q.q x * (t.q x * conj (q.q x)) = t.q x
  rw [mul_left_comm,cancel_unit (q.unit x),mul_one]

def Regular (n : ℕ) [NeZero n] [Module (ZMod n) G] (M : AddSubgroup (Form G)) :=
  ∀ B ∈ M, ∀ s : B = transpose B, (Sym.scalar n B s).regular

theorem represent [Module (ZMod n) G] (h : Regular n M) : Represented n M := by
  intro t e
  let b := Sym.scalar n t.B t.symmetric
  obtain ⟨q,u⟩ := b.scalar_iff.mpr (h _ e t.symmetric)
  have d : Fits (q,t.B) := by
    intro x y
    change primitive n (q (x+y)-q x-q y) = t.B y x
    rw [u x y,show q x+q y+b.form x y-q x-q y = b.form x y by abel,b.commute]
    exact eval_row _ _
  obtain ⟨χ,a⟩ := shift_table d t rfl
  exact ⟨_,a⟩

end Predictor

end QIso.Fourier

