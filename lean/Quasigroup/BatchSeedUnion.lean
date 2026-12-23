import Quasigroup.BatchSeedSingle

/-! Reuse each single-class list in every requested subfamily. The union avoids the old set and still generates all its points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} (V : Family P)
  {k : ℕ}
set_option maxHeartbeats 2300000

def pool (J : Finset V.Names) : Finset α := J.biUnion (roots V)

theorem small (h : Cap V k) (J : Finset V.Names) : (pool V J).card ≤ J.card*k :=
  card_biUnion_le_card_mul _ _ _ (fun i _ => (few V h i).1)

theorem live {J : Finset V.Names} {x : α} (r : x ∈ pool V J) :
    x ∉ V.H.S ∧ V.label x ∈ J := by
  obtain ⟨i,h,m⟩ := mem_biUnion.mp r
  exact ⟨fresh V i m,(present V i m).symm ▸ h⟩

theorem disjoint (J : Finset V.Names) : Disjoint V.H.S (pool V J) :=
  Finset.disjoint_left.mpr (fun _ h r => (live V r).1 h)

theorem inside (J : Finset V.Names) : ↑V.H.S ∪ ↑(pool V J) ⊆ V.row J :=
  Set.union_subset (V.old J) (fun _ p => Or.inr (live V p).2)

theorem full (J : Finset V.Names) : P.gen (↑V.H.S ∪ ↑(pool V J)) = P.gen (V.row J) := by
  refine Set.Subset.antisymm (P.gen_mono (inside V J)) (P.gen_le (P.gen_closed _) ?_)
  intro x e
  rcases e with old|t
  · exact P.seed _ (Or.inl old)
  have p : x ∈ P.gen (↑V.H.S ∪ ↑(roots V (V.label x))) := by
    rw [generated]
    exact P.seed _ (Or.inr (mem_singleton_self _))
  exact P.gen_mono (Set.union_subset_union (Set.Subset.refl _) (fun _ r =>
    mem_biUnion.mpr ⟨_,t,r⟩)) p

theorem covers (J : Finset V.Names) : V.row J ⊆ P.gen (↑V.H.S ∪ ↑(pool V J)) := by
  rw [full]
  exact P.seed _
end QIso.BatchSeed

