import Quasigroup.PrimeCutsAction
import Quasigroup.WiringTrim

/-! Group axes of equal characteristic without repeating any coordinate. Both the axis set and each fiber may have arbitrary finite cardinality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000

abbrev Keys := ULift.{u} ↥(Finset.univ.image fun i => (A i).p)

def key (i : I) : Keys A :=
  ⟨⟨(A i).p,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩⟩

def char (j : Keys A) := j.down.val

theorem distinct : Function.Injective (char A) :=
  fun _ _ e => ULift.ext _ _ (Subtype.ext e)

theorem prime (j : Keys A) : (char A j).Prime := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp j.down.property
  rw [char,←e]
  exact (A i).prime

abbrev Row (j : Keys A) := ∀ i : {i // key A i = j}, (A i.val).V

theorem exp (j : Keys A) (x : Row A j) : char A j • x = 0 := by
  funext i
  change char A j • x i = 0
  rw [← congrArg (char A) i.property]
  exact (A i.val).exponent _

def pack : Tuple A ≃ (∀ j, Row A j) where
  toFun x _ i := x i.val
  invFun y i := y (key A i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl

def action (j : Keys A) : Changes A →* AddAut (Row A j) where
  toFun g := {
    toFun x i := g i.val (x i)
    invFun y i := (g i.val).symm (y i)
    left_inv _ := funext fun _ => AddEquiv.symm_apply_apply _ _
    right_inv _ := funext fun _ => AddEquiv.apply_symm_apply _ _
    map_add' _ _ := funext fun _ => map_add _ _ _
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end QIso.ShearPlan

