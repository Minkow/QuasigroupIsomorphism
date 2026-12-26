import Supplement.AlternatingGroup.Classes
import Supplement.Outer.Derived

/-!
# Stability under the derived subgroup

In degree six both order-three classes have the same cardinality.
Every square fixes the class of the three-cycles, which is enough:
every commutator is a product of three squares.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

open Outer
variable {x y : alternatingGroup I}

def Preserves (x : alternatingGroup I) (e : MulAut (alternatingGroup I)) := IsConj x (e x)

theorem transport (e : MulAut (alternatingGroup I)) (h : IsConj x y) :
    IsConj (e x) (e y) := by
  obtain ⟨c,u⟩ := isConj_iff.mp h
  subst y
  rw [map_mul,map_mul,map_inv]
  exact isConj_iff.mpr ⟨e c,rfl⟩

theorem preserves_closed (x : alternatingGroup I) : Closed (Preserves x) :=
  ⟨IsConj.refl x,fun {e _} a b => IsConj.trans a (transport e b)⟩

theorem squares (h : 5 ≤ Fintype.card I) (hx : x.val.IsThreeCycle)
    (e : MulAut (alternatingGroup I)) : Preserves x (e*e) := by
  by_cases w : Preserves x e
  · exact (preserves_closed x).mul w w
  have l : ¬ Preserves x e⁻¹ := fun t => w (by simpa using (preserves_closed x).inv t)
  have u := ((alternatives h e⁻¹ hx).resolve_left l).2
  have v := ((alternatives h e hx).resolve_left w).2
  have m := transport e (repeated (by decide : 2 ≤ 2) u v)
  rw [MulAut.apply_inv_self] at m
  exact m

theorem derived_preserves (h : 5 ≤ Fintype.card I) (hx : x.val.IsThreeCycle) :
    ∀ e ∈ derivedSeries (MulAut (alternatingGroup I)) 1, Preserves x e := by
  apply step (n := 0) (P := fun _ => True) (preserves_closed x) (fun _ _ => trivial)
  intro f g _ _
  have t := (preserves_closed x).mul
    ((preserves_closed x).mul (squares h hx f) (squares h hx (f⁻¹*g))) (squares h hx g⁻¹)
  rw [show f*f*(f⁻¹*g*(f⁻¹*g))*(g⁻¹*g⁻¹) = ⁅f,g⁆ by rw [commutatorElement_def]; group] at t
  exact t

theorem image_three (h : 5 ≤ Fintype.card I) {e : MulAut (alternatingGroup I)}
    (hx : x.val.IsThreeCycle) (w : Preserves x e) (hy : y.val.IsThreeCycle) :
    (e y).val.IsThreeCycle := by
  have u := IsConj.trans w (transport e (alternatingGroup.isThreeCycle_isConj h hx hy))
  have t := cycle_map 1 u
  exact (show x.val.cycleType = (e y).val.cycleType from t).symm.trans hx.cycleType

end QIso.Supplement.AltAction
