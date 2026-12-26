import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint eigenvectors for commuting operators

Restriction to one eigenspace at a time suffices. Independence uses a
separate separating operator for each pair of joint characters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Finset
universe u v w t
variable {C : Type u} [Field C] {Z : Type v} [AddCommGroup Z] [Module C Z]
  {I : Type w} {J : Type t}

theorem common [IsAlgClosed C] [FiniteDimensional C Z] (T : I → End C Z)
    (comm : ∀ i j z, T i (T j z) = T j (T i z))
    (s : Finset I) (U : Submodule C Z) (nz : ∃ z ∈ U, z ≠ 0)
    (stable : ∀ i z, z ∈ U → T i z ∈ U) :
    ∃ z ∈ U, z ≠ 0 ∧ ∀ i ∈ s, ∃ a : C, T i z = a • z := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨z,h,n⟩ := nz
    exact ⟨z,h,n,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v,hv,nv⟩ := nz
    letI : Nontrivial U := ⟨⟨⟨v,hv⟩,0,fun e => nv (congrArg Subtype.val e)⟩⟩
    let L : End C U := (T i).restrict (stable i)
    obtain ⟨a,ha⟩ := L.exists_eigenvalue
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    let W := U ⊓ (T i).eigenspace a
    have n : ∃ z ∈ W, z ≠ 0 := by
      refine ⟨x.val,⟨x.property,End.mem_eigenspace_iff.mpr ?_⟩,
        fun e => hx.2 (Subtype.ext e)⟩
      exact congrArg Subtype.val hx.apply_eq_smul
    have st (j : I) (z : Z) (hz : z ∈ W) : T j z ∈ W := by
      refine ⟨stable j _ hz.1,End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm,End.mem_eigenspace_iff.mp hz.2,map_smul]
    obtain ⟨z,m,b,l⟩ := ih W n st
    refine ⟨z,m.1,b,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨_,End.mem_eigenspace_iff.mp m.2⟩
    exact l j h

theorem independent (T : I → End C Z) (z : J → Z) (a : J → I → C)
    (nz : ∀ j, z j ≠ 0) (eig : ∀ j i, T i (z j) = a j i • z j)
    (sep : ∀ j k, j ≠ k → ∃ i, a j i ≠ a k i) :
    LinearIndependent C z := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c e j hj
    by_cases eq : ∀ k ∈ s, k = j
    · rw [Finset.sum_eq_single_of_mem j hj (fun k m h => (h (eq k m)).elim)] at e
      exact (smul_eq_zero.mp e).resolve_right (nz j)
    push_neg at eq
    obtain ⟨k,hk,ne⟩ := eq
    obtain ⟨i,diff⟩ := sep j k ne.symm
    let b (l : J) := c l * (a l i - a k i)
    have r : ∑ l ∈ s.erase k, b l • z l = 0 := by
      have total := Finset.add_sum_erase s (fun l => b l • z l) hk
      simp only [show b k = 0 by simp [b],zero_smul,zero_add] at total
      rw [total]
      have f (l : J) : b l • z l = T i (c l • z l) - a k i • (c l • z l) := by
        rw [map_smul,eig,smul_smul,smul_smul,←sub_smul,mul_comm (a k i)]
        simp only [b,mul_sub]
      simp only [f,sum_sub_distrib,←map_sum,←Finset.smul_sum,e,map_zero,smul_zero,sub_zero]
    exact (mul_eq_zero.mp (ih _ (erase_ssubset hk) b r j (mem_erase.mpr ⟨ne.symm,hj⟩))).resolve_right
      (sub_ne_zero.mpr diff)

end QIso.Supplement.Alternating
