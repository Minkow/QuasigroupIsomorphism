import Quasigroup.ReducedAction

/-!
# Removing all nonabelian sections with one action

For N normal in G, take the action of G on the socle of N/rad(N).
The intersection of its kernel with N is exactly rad(N). The theorem
bounds the index. Algorithms for computing these groups on permutation
inputs are separate external results.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup
universe u
variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

omit [Finite G] in
theorem kernel_index_bits (f : G →* H) : Real.logb 2 f.ker.index ≤ bits H := by
  rw [Subgroup.index_eq_card]
  exact bits_mono (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)

theorem soluble_cut (two : PairGeneration.{u}) (N : Subgroup G) [N.Normal] :
    ∃ L : Subgroup G, L.Normal ∧ IsSolvable (N ⊓ L : Subgroup G) ∧
      (∀ M : Subgroup N, M.Normal → IsSolvable M → M ≤ L.subgroupOf N) ∧
      Real.logb 2 L.index ≤ xi N * (2 + Real.logb 2 (2 + xi N)) := by
  obtain ⟨T,t,fin,q,onto,sol,h⟩ := reduced_quotient N
  obtain ⟨ψ,comm⟩ := h.conjugation N q onto
  have eq : ψ.ker.subgroupOf N = q.ker := by
    ext x
    change ψ x.val = 1 ↔ q x = 1
    rw [comm,← map_one (onSocle T)]
    exact h.faithful.eq_iff
  refine ⟨ψ.ker,inferInstance,?_,?_,(kernel_index_bits ψ).trans
    (h.aut_cost two (xi_quotient q onto))⟩
  · haveI : IsSolvable (ψ.ker.subgroupOf N) := eq.symm ▸ sol
    let f : (N ⊓ ψ.ker : Subgroup G) →* (ψ.ker.subgroupOf N) :=
      (inclusion (show N ⊓ ψ.ker ≤ N from inf_le_left)).codRestrict _
        (fun x => x.property.2)
    apply solvable_of_solvable_injective (f := f)
    intro x y hxy
    exact Subtype.ext (congrArg (fun t : ψ.ker.subgroupOf N => t.val.val) hxy)
  · intro M nm sm
    rw [eq]
    apply (Subgroup.map_eq_bot_iff _).mp
    exact h _ (nm.map q onto) (solvable_of_surjective (q.subgroupMap_surjective _))

end QIso.Factors
