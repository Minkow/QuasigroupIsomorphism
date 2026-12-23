import Quasigroup.BatchSeedGain

/-! Any enumeration, even with repetitions, gives the entire requested closure. Its size bounds both the number of roots and the number of saturation runs. -/
set_option autoImplicit false
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)
  {k : ℕ}

namespace Valid
variable {P} {S : Finset α} {X : List α} {b : Batch α}
    (h : Valid P S X b)

include h
theorem span_eq : (↑b.span : Set α) = P.gen (↑S ∪ ↑b.roots.toFinset) := by
  rw [h.cache,←coe_union]
  exact Set.ext (P.in_generated _)

theorem gen {B : Set α} (list : ∀ x, x ∈ X ↔ x ∈ B) :
    P.gen (↑S ∪ ↑b.roots.toFinset) = P.gen (↑S ∪ B) := by
  refine Set.Subset.antisymm (P.gen_mono (Set.union_subset_union (Set.Subset.refl _)
    (fun x m => (list x).mp (h.inside _ (List.mem_toFinset.mp m))))) ?_
  apply P.gen_le (P.gen_closed _)
  rw [←h.span_eq]
  exact Set.union_subset (fun _ m => h.contains (mem_union_left _ m))
    (fun x m => h.covered x ((list x).mpr m))

theorem bound {B : Set α} (list : ∀ x, x ∈ X ↔ x ∈ B)
    (pos : 0 < S.card) (room : (P.gen (↑S ∪ B)).ncard ≤ 2^k*S.card) :
    b.roots.length ≤ k ∧ b.fills ≤ k+1 := by
  rw [←h.gen list,←h.span_eq,Set.ncard_coe_finset] at room
  have t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (h.paid.trans room) pos)
  exact ⟨t,h.count.trans_le (Nat.add_le_add_right t 1)⟩

end Valid
end QIso.BatchSeed

