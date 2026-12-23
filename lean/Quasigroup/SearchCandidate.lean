import Quasigroup.SearchStage

/-! Enlarge the last nonzero derived image by the central kernel.
No generators of the kernel of the presenting homomorphism are needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

structure Candidate (s : Source J G b) (π : G →* Q) (R : Subgroup Q) (S : List J) : Prop where
  norm : (s.image S).Normal
  larger : π.ker < s.image S
  ab : (s.image S).map π ≤ cent ((s.image S).map π)
  inside : s.image S ≤ cent (R.comap π)
  short : S.length ≤ b

def Source.candidate (s : Source J G b) (test : G → Bool) (V T : List J) :=
  select s.member (s.last test b T ++ V)

theorem Stage.candidate [Finite J] [Finite G] [Finite Q] [IsSolvable Q]
    (d : Stage s π R T) (rep : s.image V = π.ker)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)
    (live : s.dark test T ≠ true) :
    Candidate s π R (s.candidate test V T) := by
  haveI := d.normal
  have bound : Nat.card ((s.image T).map π) < 2^(b+1) := by
    have t : Nat.card ((s.image T).map π) ≤ Nat.card (s.image T) :=
      Nat.card_le_card_of_surjective _ (π.subgroupMap_surjective _)
    have u : Nat.card (s.image T) ≤ Nat.card (groupOf T) :=
      Nat.card_le_card_of_surjective _ (s.proj.subgroupMap_surjective _)
    exact t.trans_lt (u.trans_lt ((Subgroup.card_le_card_group _).trans_lt s.room))
  obtain ⟨_,norm,le,nz,ab⟩ := s.last_ok test ok b T d.short
    (mt (s.dark_iff test ok T).mpr live) bound
  let W := s.last test b T
  haveI : (s.image W).Normal := s.normal
  have eq : s.image (s.candidate test V T) = s.image W ⊔ π.ker := by
    rw [Source.candidate,Source.image,Short.generates s.test]
    exact (s.join W V).trans (by rw [rep])
  have k : π.ker.map π = ⊥ := (Subgroup.map_eq_bot_iff _).mpr le_rfl
  refine ⟨?_,?_,?_,?_,s.selected _⟩
  · rw [eq]; infer_instance
  · rw [eq]
    exact lt_of_le_not_ge le_sup_right fun a =>
      nz ((Subgroup.map_eq_bot_iff _).mpr (le_sup_left.trans a))
  · rw [eq,Subgroup.map_sup,k,sup_bot_eq]
    exact commutator_eq_bot_iff_le_centralizer.mp ab
  rw [eq,←d.image]
  exact sup_le le d.contains

theorem Candidate.central (c : Candidate s π R S) :
    π.ker ≤ middle (s.image S) :=
  le_inf c.larger.le (cent_flip (c.inside.trans (centralizer_le (ker_le_comap π R))))

end QIso.Soluble.Search
