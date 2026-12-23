import Quasigroup.SearchMinimum

/-! Correctness and size of the selected minimal normal subgroup.
Only projected sizes are compared, so a large common kernel is harmless. -/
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

namespace Source
variable (s : Source J G b)

variable [Finite J] [Finite Q] {μ : J →* Q} (onto : Function.Surjective μ)
    {test : J → Bool} (ok : ∀ g, test g = true ↔ g ∈ μ.ker)
    {n : ℕ} (lim : Nat.card ((groupOf S).map μ) ≤ n)

def minimalList (test : J → Bool) (n : ℕ) (S : List J) :=
  s.conjugates (s.pick test n S)

include ok lim onto in
theorem minimalList_ok [((groupOf S).map μ).Normal] (nz : (groupOf S).map μ ≠ ⊥) :
    let A := (groupOf (s.minimalList test n S)).map μ
    Socle.Atom A ∧ A ≤ (groupOf S).map μ := by
  dsimp only [minimalList]
  rw [s.normal_image onto]
  let x := s.pick test n S
  have chosen := s.pick_mem ok lim nz
  have m := List.argmin_mem chosen
  obtain ⟨inA,ne⟩ := represented ok lim m
  have le : normalClosure {μ x} ≤ (groupOf S).map μ :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr inA)
  refine ⟨⟨inferInstance,?_,?_⟩,le⟩
  · intro e
    have t : μ x ∈ normalClosure {μ x} := subset_normalClosure (Set.mem_singleton _)
    rw [show normalClosure {μ x} = _ from e,mem_bot] at t
    exact ne t
  intro H norm sub alive
  haveI := (Subgroup.nontrivial_iff_ne_bot _).mpr alive
  obtain ⟨q,ne⟩ := exists_ne (1 : H)
  obtain ⟨t,r,f⟩ := (visits μ ok lim (q := q.val)).mp
    ⟨le (sub q.property),fun z => ne (Subtype.ext z)⟩
  have inside : normalClosure {μ t} ≤ H :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (f.symm ▸ q.property))
  have small := List.le_of_mem_argmin r chosen
  rw [s.score_eq onto ok lim m,s.score_eq onto ok lim r] at small
  exact (Subgroup.eq_of_le_of_card_ge sub (small.trans (Subgroup.card_le_of_le inside))).ge

omit [Finite J] in
include ok lim in
theorem trials : (nontrivialReps test S n).length ≤ n := by
  apply (List.length_filter_le ..).trans
  exact (enumeration_order μ ok lim).le.trans lim

end Source

end QIso.Soluble.Search
