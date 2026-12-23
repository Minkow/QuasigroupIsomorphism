import Quasigroup.ParaUniform

/-! Every equivariant additive upper-right block is multiplication by
one field scalar. Trace diagonals are recovered by a slide with coincident endpoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable {F : Matrix I I K → Op I K}

variable [Fintype I] (h : Rule s (turn .pos .neg s) F)

def scale (c : K) (Z : Matrix I I K) : Op I K :=
  AddMonoidHom.mk' (fun v => c • (Z *ᵥ v)) (by
    intro v w
    simp only [mulVec_add,smul_add])

omit [DecidableEq I] in
theorem scale_apply (c : K) (Z : Matrix I I K) (v : I → K) :
    scale c Z v = c • (Z *ᵥ v) := rfl

theorem scale_rule (s : Shape K) (c : K) :
    Rule s (turn .pos .neg s) (scale (I := I) c) := by
  constructor
  · intro X Y _ _
    apply AddMonoidHom.ext
    intro v
    rw [AddMonoidHom.add_apply,scale_apply,scale_apply,scale_apply,add_mulVec,smul_add]
  intro k i t _ X _ _
  apply AddMonoidHom.ext
  intro v
  rw [turn_apply,scale_apply,scale_apply,Side.vec_matrix,Side.vec_matrix]
  simp only [Shape.shift,dst,src,coeff,map_neg,neg_neg,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc]

theorem scale_sample (s : Shape K) (c : K) (ij : i ≠ j) (z u : K) :
    sample s (scale c) i j z u = c * (z*u) := by
  rw [sample,scale_apply,Pi.smul_apply,smul_eq_mul,Shape.pair,add_mulVec,
    single_mulVec,single_mulVec,Pi.add_apply,Function.update_self,Function.update_of_ne ij,
    Pi.zero_apply,add_zero,Pi.single_eq_same]

variable (large : 5 ≤ Fintype.card I)
include h large

theorem upper : ∃ c : K, ∀ X, s.Good X → F X = scale c X := by
  obtain ⟨c,same⟩ := scalar_exists h large
  have g := scale_rule (I := I) s c
  refine ⟨c,h.agree g (fun i => (vacant large i i i i).elim fun a t => ⟨a,t.1⟩) ?_⟩
  intro i j ij z
  apply test_entries
  intro r a u
  by_cases yes : (r = i ∧ a = j) ∨ (r = j ∧ a = i)
  · rcases yes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (same _ _ ij z u).trans (scale_sample s c ij z u).symm
    rw [s.exchange]
    exact (same _ _ ij.symm _ u).trans (scale_sample s c ij.symm _ u).symm
  have e : entry r a u (F (s.pair i j z)) = 0 := by
    by_contra nz
    exact yes (double_support h large ij u z nz).2.2
  rw [e,eq_comm]
  by_contra nz
  exact yes (double_support g large ij u z nz).2.2

end QIso.Parabolic
