import Quasigroup.NormalGateCentral

/-! The subgroup detected by the test contains every normal cut with soluble intersection with N. It is enough to know that the old cut caught every soluble normal subgroup of N. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable [N.Normal] {L : Subgroup G} [L.Normal]

theorem contained (N L : Subgroup G) [N.Normal] [L.Normal] : L ≤ gate N (N ⊓ L) := by
  intro g h
  rw [mem]
  intro x u
  have v := commutator_mem_commutator h u
  exact ⟨commutator_le_right _ _ v,commutator_le_left _ _ v⟩

theorem below (span : groupOf T = N) (g : G) : obstruction T g ≤ N := by
  apply normalClosure_le_normal
  intro z m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact commutator_le_right ⊤ N
    (commutator_mem_commutator (mem_top g) (span ▸ (subset_closure h : x ∈ groupOf T)))

theorem kernel (sol : IsSolvable (N ⊓ L : Subgroup G)) :
    IsSolvable (N ⊓ gate N (N ⊓ L) : Subgroup G) := by
  refine soluble_of_commutator (commutator_le.mpr ?_) sol
  exact fun g h x u => (mem g).mp h.2 x u.1

omit [N.Normal] [L.Normal] in
theorem caught (all : ∀ M : Subgroup N, M.Normal → IsSolvable M → M ≤ L.subgroupOf N)
    (B : Subgroup G) [B.Normal] (le : B ≤ N) (s : IsSolvable B) : B ≤ N ⊓ L := by
  haveI : IsSolvable (B.subgroupOf N) :=
    solvable_of_solvable_injective (f := (subgroupOfEquivOfLe le).toMonoidHom)
      (subgroupOfEquivOfLe le).injective
  have a := all (B.subgroupOf N) (by unfold subgroupOf; infer_instance) inferInstance
  exact fun x h => ⟨le h,a (show (⟨x,le h⟩ : N) ∈ B.subgroupOf N from h)⟩

theorem detected (sol : IsSolvable (N ⊓ L : Subgroup G))
    (all : ∀ M : Subgroup N, M.Normal → IsSolvable M → M ≤ L.subgroupOf N)
    (span : groupOf T = N) (g : G) :
    g ∈ gate N (N ⊓ L) ↔ IsSolvable (obstruction T g) := by
  rw [enough span]
  constructor
  · exact fun h => solvable_of_solvable_injective (f := inclusion h) (inclusion_injective h)
  intro s
  haveI : (obstruction T g).Normal := by unfold obstruction; infer_instance
  exact caught all (obstruction T g) (below span g) s

end QIso.NormalGate

