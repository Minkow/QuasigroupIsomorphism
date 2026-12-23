import Quasigroup.SmallMoveTour

/-! Refine an existing generating list using one subgroup traversal. Its number of representatives times the index already paid never exceeds the final index. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Short
universe u
variable {G : Type u} [Group G] {H K : Subgroup G} {Y : Type u} [MulAction G Y]
  [DecidableEq Y] (V : List Y) (m : ℕ) {S : List G} (gen : groupOf S = H)
open Gluing.Patch
set_option maxHeartbeats 570000

omit [DecidableEq Y] in
theorem inherit_base (base : Sims.Base (⊤ : Subgroup G) V) (H : Subgroup G) :
    Sims.Base (⊤ : Subgroup H) V :=
  fun g _ h => Subtype.ext (base g.val (mem_top _) h)

def refineList (gen : groupOf S = H) (f : H → Bool) (n : ℕ) : List H × List G :=
  let R := SmallMove.cross V m (Isolation.asKeys gen) f n
  (R.1,R.2.map H.subtype)

variable [Finite G] [Finite Y] (base : Sims.Base (⊤ : Subgroup G) V) (deg : Nat.card Y ≤ m)
  {n : ℕ} {f : H → Bool}

include gen base deg

theorem refine_exact (sub : K ≤ H) (ok : ∀ g, f g = true ↔ g.val ∈ K) (b : K.index ≤ n) :
    let L := refineList V m gen f n
    Covers (K.subgroupOf H) L.1 ∧ L.1.length * H.index ≤ K.index ∧
      groupOf L.2 = K ∧ 2^L.2.length ≤ Nat.card G := by
  have j : (K.subgroupOf H).index * H.index = K.index := relIndex_mul_index sub
  have u := (Nat.le_mul_of_pos_right _ (show 0 < H.index by rw [H.index_eq_card]; exact Nat.card_pos)).trans (j.le.trans b)
  obtain ⟨a,r,t,s⟩ := SmallMove.cross_exact V m (Isolation.asKeys gen) (inherit_base V base H)
    deg (Isolation.all_keys gen) ok (J := K.subgroupOf H) u
  refine ⟨a,(Nat.mul_le_mul_right _ r).trans j.le,?_,?_⟩
  · simp only [refineList,Sims.project,t,map_subgroupOf_eq_of_le sub]
  · simp only [refineList,List.length_map]
    exact s.trans (Nat.card_le_card_of_injective H.subtype H.subtype_injective)

end QIso.RowScan

