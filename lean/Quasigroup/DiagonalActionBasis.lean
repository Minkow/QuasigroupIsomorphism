import Quasigroup.WiringCommon
import Quasigroup.PrimeTables
import Quasigroup.SLGenerate

/-! Move between the given prime vector space and its coordinate matrices by one common basis, used for the determinant and the support tuple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}

abbrev Primal := Fin B.dim → ZMod B.p
abbrev Special := SpecialLinearGroup (Fin B.dim) (ZMod B.p)

def chart : B.V ≃+ Primal B := (Module.finBasis (ZMod B.p) B.V).equivFun.toAddEquiv

theorem product (g : AddAut B.V) (x : B.V) :
    (B.matrix g).val *ᵥ chart B x = chart B (g x) :=
  LinearMap.toMatrix_mulVec_repr (Module.finBasis _ _) (Module.finBasis _ _) (B.action g) x

def back (g : B.Ringˣ) : AddAut B.V :=
  (Congruence.Ranks.equiv
    (Units.map B.coords.symm.toAlgHom.toRingHom.toMonoidHom g)).toAddEquiv

theorem back_to (g : B.Ringˣ) : B.matrix (back B g) = g := by
  apply Units.ext
  change B.coords (B.coords.symm g.val) = g.val
  exact B.coords.apply_symm_apply _

def special : Special B →* AddAut B.V where
  toFun g := back B (SpecialLinearGroup.toGL g)
  map_one' := B.faithful (by rw [map_one,back_to,map_one])
  map_mul' g h := B.faithful (by rw [map_mul,map_mul,back_to,back_to,back_to])

def det : AddAut B.V →* (ZMod B.p)ˣ :=
  GeneralLinearGroup.det.comp B.matrix

theorem det_val (g : AddAut B.V) : (det B g).val = (B.matrix g).val.det := rfl

theorem mat (g : Special B) : (B.matrix (special B g)).val = g.val :=
  congrArg Units.val (back_to B _)

theorem special_det (g : Special B) : det B (special B g) = 1 := by
  apply Units.ext
  rw [det_val,mat]
  exact g.property

theorem lift {g : AddAut B.V} (h : det B g = 1) : ∃ x, special B x = g := by
  let x : Special B := ⟨(B.matrix g).val,congrArg Units.val h⟩
  exact ⟨x,B.faithful (Units.ext (mat B x))⟩

end QIso.DiagonalAction

