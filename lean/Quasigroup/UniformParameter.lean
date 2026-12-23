import Quasigroup.CornerRoot
import Quasigroup.RectOperator
import Quasigroup.BlockRoots

/-! A common block operator yields the rectangular parameter law
on every off-diagonal position, also in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Uniform
open Corners Module
universe u v w d
variable {I : Type v} {B : Type w} [AddCommGroup B]
    {K : Type d} [Field K] [Module K B] {C : Type u} [Group C]
    [DistribMulAction C (Blocks (fun _ : I => B))] {i j k : I}
    {d : I → C} {A : End K B}

def Admissible (K : Type*) [Field K] {B : Type*} [AddCommGroup B] [Module K B] (A : End K B) :=
  (A = -1 ∧ (2:K) ≠ 0) ∨ ((2:K) = 0 ∧ A*A = A+1)

namespace Admissible
variable (h : Admissible K A)

theorem even (e : (2:K) = 0) (v : End K B) : v+v = 0 := by
  rw [←two_smul K,e,zero_smul]

include h in
theorem law : ParameterLaw (post B A) (pre B A) := by
  rcases h with ⟨rfl,n⟩|⟨n,s⟩
  · left
    constructor
    · apply AddMonoidHom.ext
      intro X
      change (-1 : End K B)*X = X*(-1)
      simp
    intro X
    let Y := -((2 : K)⁻¹ • X)
    refine ⟨Y,?_⟩
    change (-1 : End K B)*Y-Y = X
    rw [neg_mul,one_mul,sub_eq_add_neg,←two_smul K]
    dsimp only [Y]
    rw [neg_neg,smul_inv_smul₀ n]
  right
  refine ⟨?_,even n,?_,?_⟩
  · apply AddMonoidHom.ext
    intro X
    change A*(X*A) = A*X*A
    rw [mul_assoc]
  · apply AddMonoidHom.ext
    intro X
    change A*(A*X) = A*X+X
    rw [←mul_assoc,s,add_mul,one_mul]
  apply AddMonoidHom.ext
  intro X
  change X*A*A = X*A+X
  rw [mul_assoc,s,mul_add,mul_one]

end Admissible

structure Acts (d : I → C) (A : End K B) : Prop where
  onBlock : ∀ i (v : Blocks (fun _ : I => B)), (d i • v) i = A (v i)
  away : ∀ i (v : Blocks (fun _ : I => B)) j, j ≠ i → (d i • v) j = v j
  law : Admissible K A

end QIso.BlockTest.Uniform
