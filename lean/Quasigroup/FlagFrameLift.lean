import Quasigroup.FlagFrameAction

/-! An automorphism of one quotient lifts to the ambient space with identity on every disjoint interval, irrespective of the chosen extensions and sections there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}

variable (a : AddAut D.axis.V)

def adjust : B.V →+ B.V :=
  AddMonoidHom.id _ + D.write.comp (a.toAddMonoidHom.comp D.read - D.read)

theorem adjusts (x : B.V) : adjust a x = x + D.write (a (D.read x) - D.read x) := rfl

theorem reads (x : B.V) : D.read (adjust a x) = a (D.read x) := by
  rw [adjusts,map_add,read_write]
  abel

theorem reverse (x : B.V) : adjust a⁻¹ (adjust a x) = x := by
  rw [adjusts a⁻¹,reads,AddAut.apply_inv_self,adjusts,add_assoc,← map_add,sub_add_sub_cancel,
    sub_self,map_zero,add_zero]

def lift : AddAut B.V where
  toFun := adjust a
  invFun := adjust a⁻¹
  left_inv := reverse a
  right_inv := by simpa only [inv_inv] using reverse a⁻¹
  map_add' := map_add _

theorem above (x : B.V) : lift a x - x ∈ D.hi := by
  change adjust a x - x ∈ _
  rw [adjusts,add_sub_cancel_left]
  exact D.write_in _

theorem below (h : x ∈ D.lo) : lift a x = x := by
  change adjust a x = _
  rw [adjusts,D.vanishes h,map_zero,sub_zero,map_zero,add_zero]

theorem stable_lift : D.Stable (lift a) := by
  refine ⟨fun x m => by rwa [below a m],?_⟩
  intro x m
  simpa only [sub_add_cancel] using D.hi.add_mem (above a x) m

theorem arises : motion (stable_lift a) = a := by
  apply AddEquiv.ext
  intro x
  change D.read (adjust a (D.write x)) = _
  rw [reads,read_write]

theorem remote (E : Slice B) (h : E.hi ≤ D.lo ∨ D.hi ≤ E.lo) : E.Quiet (lift a) := by
  intro x m
  rcases h with h|h
  · rw [below a (h m),sub_self]
    exact E.lo.zero_mem
  exact h (above a x)

end Slice

end QIso.FlagFrame

