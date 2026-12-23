import Quasigroup.ResidualScanIndex

/-! Identify the actual solver call count with a relative index. Nested residual groups can only decrease this number. Normality is unnecessary. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
open Short Schreier Subgroup Gluing Gluing.Calls
universe u
variable {G : Type u} [Group G] [Finite G]
    {H J : Subgroup G} {b : ℕ}
    {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (bound : H.index ≤ b)
set_option maxHeartbeats 610000

variable {M : Type u} [AddCommGroup M] [DistribMulAction G M] (solve : Solver H M)

include ok hit bound in
theorem actual (S : List G) (P : Patch (groupOf S) M) (v : M) :
    let q := partition H (internal S) hit ok bound (internal_all S)
    let L := q.branches P v solve
    L.length = H.relIndex (groupOf S) ∧ L.length ≤ b ∧
    2^q.keys.length ≤ Nat.card (groupOf S) ∧
    (afterCut hit ok bound solve S P v).val =
      Soluble.shrink (fun g U => member g.val (U.map (groupOf S).subtype)) (Records.join L) := by
  intro q L
  have a := index hit ok bound (internal S) (internal_all S)
  exact ⟨(List.length_map ..).trans a,q.count P v solve,q.short,rfl⟩

theorem monotone (H : Subgroup G) {J K : Subgroup G} (le : J ≤ K) :
    H.relIndex J ≤ H.relIndex K :=
  Subgroup.relIndex_le_of_le_right le (show (H.subgroupOf K).index ≠ 0 from Subgroup.index_ne_zero_of_finite)

theorem charge (H : Subgroup G) (v : H.index ≤ b) (S : List (Subgroup G)) :
    (S.map H.relIndex).sum ≤ S.length*b :=
  Soluble.sum_list _ _ _ fun J =>
    (monotone H (show J ≤ ⊤ from le_top)).trans ((Subgroup.relIndex_top_right _).le.trans v)

end QIso.ResidualScan

