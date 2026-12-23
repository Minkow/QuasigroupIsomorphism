import Quasigroup.SLOrdinary
import Quasigroup.ChangeGroup

/-! Flatten the block representation by a relabeling of the
coordinates, including the same relabeling of both matrix axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Type t} [Fintype P] [DecidableEq P]
    {I : Type w} [Fintype I] {d : I → Shape}
attribute [local instance] action

def reindex (K : Type u) [Field K] (e : P ≃ N) :
    SpecialLinearGroup N K ≃* SpecialLinearGroup P K where
  toFun g := ⟨g.val.submatrix e e,by rw [det_submatrix_equiv_self,g.property]⟩
  invFun g := ⟨g.val.submatrix e.symm e.symm,by rw [det_submatrix_equiv_self,g.property]⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    change g.val (e (e.symm i)) (e (e.symm j)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  right_inv g := by
    apply Subtype.ext
    ext i j
    change g.val (e.symm (e i)) (e.symm (e j)) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  map_mul' g h := Subtype.ext (submatrix_mul_equiv _ _ e e e).symm

def naturalAction (K N : Type*) [Field K] [Fintype N] [DecidableEq N] :
    DistribMulAction (SpecialLinearGroup N K) (N → K) where
  smul g x := g.val *ᵥ x
  one_smul x := one_mulVec x
  mul_smul g h x := (mulVec_mulVec x g.val h.val).symm
  smul_zero g := mulVec_zero g.val
  smul_add g := mulVec_add g.val

attribute [local instance] naturalAction

def back (K : Type u) [Field K] (e : P ≃ N) : (P → K) ≃+ (N → K) where
  toFun x := x ∘ e.symm
  invFun x := x ∘ e
  left_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv x := funext fun i => congrArg x (e.apply_symm_apply i)
  map_add' _ _ := rfl

def flatten (K : Type u) [Field K] (e : N ≃ Sigma (letters d)) :
    Change (reindex K e) (N → K) (NatSpace K d) where
  e := (back K e).trans (rearrange K (letters d)).toAddEquiv
  law g v := by
    change rearrange K _ ((g.val.submatrix e e *ᵥ v) ∘ e.symm) =
      g • rearrange K _ (v ∘ e.symm)
    rw [acts,LinearEquiv.symm_apply_apply,submatrix_mulVec_equiv]
    apply congrArg
    funext i
    simp

end QIso.BlockTest.Standard
