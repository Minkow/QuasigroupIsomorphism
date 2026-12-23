import Quasigroup.SLRotations
import Quasigroup.MixedCocycle
import Quasigroup.PrincipalTransfer

/-! Every cocycle on all prime-field endomorphisms of the natural
space of the displayed special linear group is a coboundary.
Only the block sizes and the field remain as parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Finite K] [CharP K p]
  {I : Type v} [Fintype I] {d : I → Shape} {i j : I}
attribute [local instance] action

open Gluing Gluing.Patch
attribute [local instance] contra Tensor.diagonal adjoint
attribute [local instance 2000] adjointSmul
open scoped TensorProduct
variable (large : 3 ≤ Fintype.card I)

include large in
theorem spare (i j : I) : ∃ l, l ≠ i ∧ l ≠ j := by
  have h : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt (Finset.card_insert_le i {j}) (by rw [Finset.card_singleton]; exact large)
  obtain ⟨l,_,e⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨l,fun a => e (by simp [a]),fun b => e (by simp [b])⟩

include large in
theorem other (i : I) : ∃ j, j ≠ i := by
  obtain ⟨j,h,_⟩ := spare large i i
  exact ⟨j,h⟩

omit [Fintype I] [Finite K] [CharP K p] [Fact p.Prime] in
theorem split_at (K : Type u) [Field K] (h : (d i).size ≤ (d j).size) :
    ∃ (L : Part K (letters d) i →ₗ[K] Part K (letters d) j)
      (U : Part K (letters d) j →ₗ[K] Part K (letters d) i),
      ∀ v, U (L v) = v := by
  let f : letters d i → letters d j := Fin.castLE h
  have fi : Function.Injective f := fun _ _ t => Fin.ext (congrArg (fun y : letters d j => y.val) t)
  let g := Function.invFun f
  refine ⟨LinearMap.funLeft K K g,LinearMap.funLeft K K f,?_⟩
  intro v
  funext r
  exact congrArg v (Function.leftInverse_invFun fi r)

variable (p K d)
include large p

theorem endomorphisms :
    HOneZero (GroupOf K (letters d)) (Maps (Part K (letters d))) := by
  have h : (Finset.univ : Finset I).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image _ (fun i => (d i).size) h
  choose L U e using fun j => split_at (i := k) (j := j) (d := d) K (hk j (Finset.mem_univ _))
  let r := Classical.arbitrary (letters d k)
  let F := family p K d
  let R := roots p K (letters d) (other large)
  intro P
  exact F.mixed R P (fun _ => 1 : Part K (letters d) k) (LinearMap.proj r)
    rfl L U e (spare large k)

end QIso.BlockTest.Standard
