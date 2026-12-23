import Quasigroup.DiagonalActionPosition

/-! One diagonal entry in each positive-dimensional factor is sufficient to restore all determinants. Zero-dimensional factors stay at the identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}

def scale (j : Fin B.dim) (x : (ZMod B.p)ˣ) :=
  Matrix.diagonal (fun k => if k = j then x.val else 1)

theorem scale_det (j : Fin B.dim) (x : (ZMod B.p)ˣ) :
    (scale B j x).det = x.val := by
  rw [scale,det_diagonal,prod_eq_single j] <;> simp_all

def unitAt (j : Fin B.dim) (x : (ZMod B.p)ˣ) : B.Ringˣ :=
  GeneralLinearGroup.mkOfDetNeZero (scale B j x) ((scale_det B j x).symm ▸ x.ne_zero)

def stretch (x : (ZMod B.p)ˣ) : AddAut B.V :=
  if h : 0 < B.dim then back B (unitAt B ⟨0,h⟩ x) else 1

theorem stretch_det (pos : 0 < B.dim) (x : (ZMod B.p)ˣ) : det B (stretch B x) = x := by
  apply Units.ext
  rw [det_val,stretch,dif_pos pos,back_to]
  exact scale_det B _ _

def representative (r : Delta A) : Changes A := fun i => stretch (A i) (r i)

variable {b : ℝ} (h : Space A m a b)
include h

theorem positive (i : I) : 0 < (A i).dim := by
  have t : (0:ℝ) < (A i).dim := by linarith [h.nonneg,h.large i]
  exact_mod_cast t

theorem det_rep (r : Delta A) : determinant A (representative A r) = r :=
  funext fun i => stretch_det (A i) (positive A h i) _

def normalize (g : Changes A) := (representative A (determinant A g))⁻¹ * g

theorem normalized (g : Changes A) : determinant A (normalize A g) = 1 := by
  rw [normalize,map_mul,map_inv,det_rep A h,inv_mul_cancel]

end QIso.DiagonalAction

