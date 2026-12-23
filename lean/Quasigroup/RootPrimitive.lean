import Quasigroup.RootEquations
import Quasigroup.RectanglePrimitive
import Quasigroup.PrincipalCocycle

/-! For the conjugation representation, the rectangle equations
give the negative of a block diagonal potential. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

attribute [local instance] adjoint
attribute [local instance 2000] adjointSmul
namespace Roots
variable (R : Roots K B G) (P : Patch G (Maps B)) (h : i ≠ j)
    (X Y : B j →ₗ[K] B i)

theorem sign (Z : ∀ i, B i →+ B i) :
    R.root i j h X • (-diag Z) - (-diag Z) =
      corner i j ((Z i).comp X.toAddMonoidHom - X.toAddMonoidHom.comp (Z j)) := by
  have z : entry X * diag Z * entry X = 0 := by
    rw [entry,diag_right]
    exact miss _ _ h.symm
  rw [adjoint_shear (x := entry X) (R.act _ _ h X) (entry_sq h X),
    mul_neg,neg_mul,add_mul,one_mul,mul_sub,mul_one,add_mul,z,add_zero,corner_sub,
    ←diag_left,←diag_right]
  unfold entry
  abel

variable {R P}

def rectangular (d : R.Supported P) : Tensor.Rectangles K B where
  D := localMap d
  law := by
    intro i j k h jk ik X Y w
    rw [local_eq _ _ _ ik,local_eq _ _ _ jk,local_eq _ _ _ h,law h X d jk ik Y]
    rfl

theorem solve_supported (d : R.Supported P)
    (e : B k) (φ : B k →ₗ[K] K) (he : φ e = 1)
    (L : ∀ i, B k →ₗ[K] B i) (U : ∀ i, B i →ₗ[K] B k)
    (split : ∀ i v, U i (L i v) = v)
    (room : ∀ r, ∃ l, l ≠ k ∧ l ≠ r) : P.Principal := by
  obtain ⟨Z,ok⟩ := (rectangular d).primitive e φ he L U split room
  refine ⟨-diag Z,fun g => (P.changed_zero (-diag Z) g).mp ?_⟩
  have all := R.gen (P.changeOrigin (-diag Z)).homogeneous (by
    intro i j h X
    rw [P.changed_zero,d _ _ h X,R.sign]
    congr 1
    apply DFunLike.ext
    intro w
    have y := ok i j h X w
    change localMap d i j X w = _ at y
    rw [local_eq _ _ _ h] at y
    exact y)
  rw [all]
  exact Subgroup.mem_top _

end Roots
end QIso.BlockTest
