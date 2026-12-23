import Quasigroup.NormRoutine

/-! In odd characteristic the obstruction space vanishes. Return
the identity and the supplied generators without an affine call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue
universe u v
variable {R : Type u} [Ring R] [StarRing R] {B : Type v} [Ring B] [StarRing B]

namespace Step
variable (D : Step R B)

abbrev Affine := ∀ A : Set Rˣ, Subgroup.closure A = D.layer.approx →
    ∀ q, {w : Reply D.layer.approx // w.Correct (D.layer.succeeds q)}

def liftSet (A : Set Rˣ) := {g : D.layer.approx | g.val ∈ A}

theorem liftSet_top {A : Set Rˣ} (gen : Subgroup.closure A = D.layer.approx) :
    Subgroup.closure (D.liftSet A) = ⊤ := by
  let H := D.layer.approx
  have cover : H.subtype '' D.liftSet A = A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    intro x hx
    have le : x ∈ D.layer.approx := gen ▸ Subgroup.subset_closure hx
    exact ⟨⟨x,le⟩,hx,rfl⟩
  have eq : (Subgroup.closure (D.liftSet A)).map H.subtype = H := by
    rw [MonoidHom.map_closure,cover,gen]
  apply top_unique
  intro x _
  have h : x.val ∈ (Subgroup.closure (D.liftSet A)).map H.subtype := eq.symm ▸ x.property
  obtain ⟨y,hy,e⟩ := h
  exact (show y = x from Subtype.ext e) ▸ hy

variable {p : ℕ} (odd : Odd p) (char : ∀ x : R, p • x = 0)

include odd char in
theorem trivial_space (q : D.layer.space) : q = 0 := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨z,hz,hs,rfl⟩ := D.layer.present q
  apply Subtype.ext
  apply D.layer.odd_zero (k+1) _ hz hs
  rw [show k+1+(k+1) = p+1 by omega,add_smul,char,one_smul,zero_add]

def oddSolve (odd : Odd p) (char : ∀ x : R, p • x = 0) : D.Affine := by
  intro A gen q
  refine ⟨.yes 1 (D.liftSet A),fun g => ?_⟩
  rw [Layer.succeeds,Reply.denotes,D.liftSet_top gen]
  exact iff_of_true ((D.trivial_space odd char _).trans (D.trivial_space odd char (-q)).symm)
    (Subgroup.mem_top _)

end Step
end QIso.Congruence
