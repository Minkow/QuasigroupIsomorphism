import Quasigroup.TensorTests
import Quasigroup.DeletedThreshold

/-! Count the action image on a quotient of the augmentation space.
There need not be a specified homomorphism to a symmetric group.
One witnessing permutation per element is sufficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

theorem image_index {G A : Type*} [Group G] [Group A] [Finite G]
    (ρ : G →* A) (H : Subgroup G) :
    Nat.card ρ.range ≤ H.index * Nat.card (H.map ρ.rangeRestrict) := by
  have cap : (H.map ρ.rangeRestrict).index ≤ H.index := by
    rw [Subgroup.index_map,MonoidHom.range_eq_top.mpr (MonoidHom.rangeRestrict_surjective _),
      Subgroup.index_top,mul_one]
    exact Subgroup.index_antitone le_sup_left
  rw [mul_comm,← (H.map ρ.rangeRestrict).card_mul_index]
  exact Nat.mul_le_mul_left _ cap

open Deleted
universe i
variable {I : Type i} [Fintype I] {F : Space p I →ₗ[ZMod p] Q.X}
  {C : Q.Candidate} (m : Model C.H F)
include m

theorem deleted_image :
    Nat.card (C.H.map (SmallSlot.action Q.G Q.X).rangeRestrict) ≤
      (Fintype.card I).factorial := by
  let ρ := SmallSlot.action Q.G Q.X
  let K := C.H.map ρ.rangeRestrict
  have tags (h : K) : ∃ σ : Equiv.Perm I, ∀ x : Space p I,
      ∃ y : Space p I, (∀ j, y.val (σ j) = x.val j) ∧ F y = h.val.val (F x) := by
    obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp h.property
    rw [← he]
    exact m.permutes g hg
  choose tag eq using tags
  have inj : Function.Injective tag := by
    intro a b e
    refine Subtype.ext (Subtype.ext (AddEquiv.ext ?_))
    intro z
    obtain ⟨x,rfl⟩ := m.onto z
    obtain ⟨y,hy,ey⟩ := eq a x
    obtain ⟨u,hu,eu⟩ := eq b x
    have same : y = u := by
      apply Subtype.ext
      funext j
      obtain ⟨j,rfl⟩ := (tag a).surjective j
      rw [hy,e,hu]
    exact ey.symm.trans ((congrArg F same).trans eu)
  apply (Nat.card_le_card_of_injective tag inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_perm]

theorem deleted_order : Q.imageSize ≤ p^(5*Q.a)*(Fintype.card I).factorial :=
  (image_index _ C.H).trans (Nat.mul_le_mul C.size (deleted_image m))

theorem deleted_cut [Nonempty I] {k : ℕ} (b : Q.Base k) (bound : 20*Q.a ≤ k) :
    ¬ NoSplit C.H := by
  intro e
  have big := lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos bound) b.big
  exact e (witness m (enough (Fact.out : p.Prime).two_le b.pos le_rfl
    (ambient m).1 big (deleted_order m)))

end Problem
end QIso.Tensor
