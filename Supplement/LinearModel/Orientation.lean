import Supplement.LinearModel.Units

/-!
# Choosing a column by reversing the source if necessary

The unit bracket has nonzero right-hand side. At least one product
in the bracket is nonzero. Inverse transpose reverses the order of
the indices, leaving the image of the representation unchanged.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

def back (N : Type) [Fintype N] [DecidableEq N] (K : Type u) [Field K] :
    SpecialLinearGroup N K →* SpecialLinearGroup N K where
  toFun g := (g⁻¹).transpose
  map_one' := by rw [inv_one]; apply Subtype.ext; simp
  map_mul' g f := by
    rw [_root_.mul_inv_rev]
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_transpose,SpecialLinearGroup.coe_mul,Matrix.transpose_mul]

theorem back_root (ij : i ≠ j) (a : K) :
    back N K (move K ij a) = move K ij.symm (-a) := by
  have t : (move K ij a)⁻¹ = move K ij (-a) := by
    apply inv_eq_of_mul_eq_one_right
    rw [add_move,add_neg_cancel,LinearPair.zero]
  change ((move K ij a)⁻¹).transpose = _
  rw [t]
  apply Subtype.ext
  simp [move,transvection]

theorem back_onto : Function.Surjective (back N K) := by
  intro g
  refine ⟨g.transpose⁻¹,?_⟩
  change ((g.transpose⁻¹)⁻¹).transpose = _
  rw [inv_inv]
  exact Subtype.ext (Matrix.transpose_transpose g.val)

theorem ParallelZero.backwards (z : ParallelZero R) : ParallelZero (R.comp (back N K)) := by
  intro i j k l ij kl il jk a b
  unfold Apart diff
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,back_root,back_root]
  exact z ij.symm kl.symm jk il _ _

def Forward (R : SpecialLinearGroup N K →* Ops V) : Prop :=
  ∃ (i j k : N) (ij : i ≠ j) (jk : j ≠ k), i ≠ k ∧
    ∃ (a b : K) (v : V), dx R ij a (dx R jk b v) ≠ 0

theorem orient (room : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤) (z : ParallelZero R) :
    ∃ θ : SpecialLinearGroup N K →* SpecialLinearGroup N K, Function.Surjective θ ∧
      ParallelZero (R.comp θ) ∧ Forward (R.comp θ) := by
  haveI : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,ij⟩ := exists_pair_ne N
  obtain ⟨k,ki,kj,_,_⟩ := Coefficient.pick4 room i j i j
  have n : dx R ki.symm 1 ≠ 0 :=
    sub_ne_zero.mpr (visible room proper ki.symm one_ne_zero)
  obtain ⟨v,h⟩ := DFunLike.ne_iff.mp n
  change dx R ki.symm 1 v ≠ 0 at h
  by_cases q : dx R ij 1 (dx R kj.symm 1 v) = 0
  · have d : dx R kj.symm 1 (dx R ij 1 v) ≠ 0 := by
      intro t
      rw [z.chain ij kj.symm ki.symm,t,add_zero,one_mul] at q
      exact h q
    refine ⟨back N K,back_onto,z.backwards,k,j,i,kj,ij.symm,ki,-1,-1,v,?_⟩
    unfold dx diff
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,back_root,back_root,neg_neg]
    exact d
  exact ⟨MonoidHom.id _,Function.surjective_id,z,i,j,k,ij,kj.symm,ki.symm,1,1,v,q⟩

end QIso.Supplement.LinearModel
