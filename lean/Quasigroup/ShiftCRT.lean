import Quasigroup.CombineShifts
import Mathlib.Data.ZMod.QuotientRing

/-! Integer projectors for a general list of pairwise coprime
orders. The empty list corresponds to the trivial cyclic group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace CRT
variable {K : Type t} [Fintype K] (m : K → ℕ)
  (h : Pairwise fun i j => (m i).Coprime (m j))

def read (i : K) : ZMod (∏ k, m k) →+ ZMod (m i) where
  toFun x := ZMod.prodEquivPi m h x i
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

def unit (i : K) := (ZMod.prodEquivPi m h).symm (fun j => if i = j then 1 else 0)

variable [NeZero (∏ k, m k)]

theorem projector (i j : K) (x : ZMod (∏ k, m k)) :
    (unit m h i).val • read m h j x = if i = j then read m h j x else 0 := by
  rw [←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  change ZMod.prodEquivPi m h (unit m h i*x) j = _
  rw [map_mul,unit,RingEquiv.apply_symm_apply,Pi.mul_apply]
  split <;> simp only [one_mul,zero_mul]
  rfl

def system : Split (read m h) where
  detect _ _ eq := (ZMod.prodEquivPi m h).injective (funext eq)
  scale i := (unit m h i).val
  isolate := projector m h

theorem factor_bound (i : K) : (system m h).scale i < ∏ k, m k :=
  ZMod.val_lt _

end CRT
end QIso.Shifts
