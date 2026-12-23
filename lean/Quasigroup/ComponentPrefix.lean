import Quasigroup.WitnessBound

/-! Keep the original denominator in the prefix test when all
successful words are in a single component of the marked set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank Y} {i : X ↪ Y} {S E : Finset X} {q L : List X}

namespace Rank

theorem list_image (i : X → Y) (L : List X) : (L.map i).toFinset = L.toFinset.image i := by
  ext
  simp

theorem pull_adds (R : Rank Y) (i : X → Y) (S : Finset X) (L : List X) :
    (R.pull i).Adds S L ↔ R.Adds (S.image i) (L.map i) := by
  simp only [Adds,pull,image_union,list_image,List.length_map]

theorem pull_has (R : Rank Y) (i : X → Y) (S : Finset X) (x : X) :
    (R.pull i).Has S x ↔ R.Has (S.image i) (i x) := by
  simp only [Has,pull,image_insert]

end Rank

namespace Prefix
variable [Fintype X] [Fintype Y] {f : List X → Prop} {C a k K l : ℕ}

def liftTest (i : X ↪ Y) (f : List X → Prop) (t : List Y) :=
  ∃ w : List X, f w ∧ w.map i = t

omit [DecidableEq X] in
theorem tally_image {p : X → Prop} {q : Y → Prop} (g : X → Y)
    (pre : ∀ y, q y → ∃ x, p x ∧ g x = y) : tally q ≤ tally p := by
  refine le_trans (card_le_card ?_) (card_image_le (s := univ.filter p) (f := g))
  intro y hy
  obtain ⟨x,hx,eq⟩ := pre y (mem_filter.mp hy).2
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩,eq⟩

theorem remaining_component (R : Rank Y) (i : X ↪ Y) (E : Finset X)
    (f : List X → Prop) (q : List X) (k : ℕ) :
    remaining R (E.image i) (liftTest i f) (q.map i) k ≤ remaining (R.pull i) E f q k := by
  let g (a : Fin k → X) := i ∘ a
  apply tally_image g
  intro t ht
  obtain ⟨⟨w,fw,eq⟩,fresh⟩ := ht
  have pre (j : Fin k) : ∃ x : X, i x = t j := by
    have u : t j ∈ w.map i := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩))
    obtain ⟨x,_,e⟩ := List.mem_map.mp u
    exact ⟨x,e⟩
  choose a ha using pre
  have he : g a = t := funext ha
  have ae : (List.ofFn a).map i = List.ofFn t := by
    rw [List.map_ofFn,show (i ∘ a) = t from he]
  have word : w = (List.ofFn a).reverse ++ q :=
    List.map_injective_iff.mpr i.injective (by rw [eq,List.map_append,List.map_reverse,ae])
  refine ⟨a,⟨?_,?_⟩,he⟩
  · rwa [← word]
  rwa [Rank.pull_adds,ae]

theorem many_component (rule : Captures C a l R (S.image i) (liftTest i f))
    (small : ∀ T : Finset Y, T.card < E.card+k → tally (R.Has T) ≤ K)
    (pos : 0 < Fintype.card Y)
    (room : 2*C^(price (a+q.length) k)*(k*K) ≤ Fintype.card Y)
    (length : q.length+k = l) (len : L.length = k)
    (witness : f (L ++ q)) (fresh : (R.pull i).Adds (q.toFinset ∪ S) L) :
    Fintype.card Y^k ≤ 2*C^(price (a+q.length) k) * remaining (R.pull i) E f q k := by
  have e : live C a (liftTest i f) k (q.map i) := by
    have g : (L.map i).length = k := by rw [List.length_map,len]
    rw [← g]
    refine backwards rule (by rw [g,List.length_map,length]) ⟨_,witness,List.map_append⟩ ?_
    rw [Rank.list_image,← image_union]
    exact (R.pull_adds ..).mp fresh
  have lower := many e (S := E.image i)
    (fun T ht => small T (lt_of_lt_of_le ht (Nat.add_le_add_right card_image_le _)))
    pos (by rw [List.length_map]; exact room)
  rw [List.length_map] at lower
  exact lower.trans (Nat.mul_le_mul_left _ (remaining_component R i E f q k))

theorem component_span (i : X ↪ Y) (R : Rank Y) (S : Finset X) :
    tally ((R.pull i).Has S) ≤ tally (R.Has (S.image i)) := by
  apply card_le_card_of_injOn i _ i.injective.injOn
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,(R.pull_has ..).mp (mem_filter.mp h).2⟩

end Prefix
end QIso.Geometry
