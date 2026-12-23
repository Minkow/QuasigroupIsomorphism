import Quasigroup.EndEntries
import Quasigroup.SLCoboundaries

/-! The elementary difference test follows from invariance under
the actual conjugation action on additive endomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N] {i j : N}

open Gluing BlockTest BlockTest.Standard
attribute [local instance] naturalAction adjoint
attribute [local instance 2000] adjointSmul

theorem action_entry (h : i ≠ j) (a : K) (f : EndSpace K N) :
    coeff (move K h a • f) =
      coeff f + diff (single i j (scales K a)) (coeff f) := by
  let x : EndSpace K N := (Matrix.toLin' (single i j a)).toAddMonoidHom
  have e : coeff x = single i j (scales K a) := by rw [linear_entries,map_single]
  have nil : x*x = 0 := by
    apply coeff.injective
    rw [map_mul,e,single_mul_single_of_ne _ _ _ _ h.symm,map_zero]
  have act (v : N → K) : move K h a • v = v + x v := by
    change (1 + single i j a : Matrix N N K) *ᵥ v = _
    rw [add_mulVec,one_mulVec]
    rfl
  rw [adjoint_shear act nil,map_mul,map_mul,map_add,map_sub,map_one,e,shear_diff]

def readHom (K N : Type*) [Field K] [Fintype N] [DecidableEq N] : EndSpace K N →+ ArrayOf K N :=
  coeff.toAddEquiv.toAddMonoidHom

variable {D : AddSubgroup (EndSpace K N)}

theorem invariant_entries (h : InvariantUnder (SpecialLinearGroup N K) D) :
    Closed (scales K) (D.map (readHom K N)) := by
  rintro i j hij a _ ⟨x,hx,rfl⟩
  refine ⟨_,D.sub_mem (h (move K hij a) x hx) hx,?_⟩
  change coeff (move K hij a • x - x) = _
  rw [map_sub,action_entry,add_sub_cancel_left]
  rfl

end QIso.Coefficient
