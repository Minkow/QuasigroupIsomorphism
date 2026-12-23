import Quasigroup.SignedPeel

/-! Reduce all but a prescribed final pair. There is no division by a
rank, nor a hypothesis on the characteristic relative to the rank. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

theorem HasRoots.trim {J : Set I} {g : G} (h : HasRoots F form J) (t : State s form J g) (hj : j ∈ J) :
    ∃ r ∈ F.region form J, State s form {j} (r*g) := by
  by_cases last : ∀ i ∈ J, i = j
  · have e : J = {j} := Set.Subset.antisymm (fun i m => last i m)
      (Set.singleton_subset_iff.mpr hj)
    exact ⟨1,one_mem _,by rw [one_mul,←e]; exact t⟩
  push Not at last
  obtain ⟨i,hi,ne⟩ := last
  obtain ⟨u,a,z⟩ := h.peel t hi hj ne
  have inc : J \ {i} ⊆ J := Set.diff_subset
  have l : j ∈ J \ {i} := ⟨hj,ne.symm⟩
  obtain ⟨v,b,w⟩ := HasRoots.trim (h.restrict inc) z l
  exact ⟨v*u,(F.region _ _).mul_mem (F.restrict inc b) a,by rw [mul_assoc]; exact w⟩
termination_by J.ncard
decreasing_by
  exact Set.ncard_lt_ncard (show J \ {i} ⊂ J from ⟨inc,fun r => (r hi).2 rfl⟩)

theorem Isometry.by_columns {a b : G} (u : Isometry s I a) (v : Isometry s I b)
    (e : ∀ d (i : I), col K a d i = col K b d i) (z : V I K) : a • z = b • z := by
  have h : Isometry s I (b⁻¹*a) := by
    intro x y
    rw [mul_smul,mul_smul,←v (b⁻¹ • (a • x)) (b⁻¹ • (a • y)),smul_inv_smul,smul_inv_smul,u]
  have eq (d : Side) (i : I) : (b⁻¹*a) • atom d i (1:K) = atom d i 1 := by
    rw [mul_smul,inv_smul_eq_iff]
    exact e d i
  have all : (b⁻¹*a) • z = z := rows fun l k => h.reads (eq _ _) _
  rw [mul_smul,inv_smul_eq_iff] at all
  exact all


end QIso.Signed
