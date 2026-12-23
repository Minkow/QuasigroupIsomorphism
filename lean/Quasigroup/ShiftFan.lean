import Quasigroup.BridgeFan

/-! Move one endpoint of a long line to its prescribed value. The
endpoint left in place can be included in the data being avoided. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S E : Finset X}
    {a b x y z : X} {h d l : ℕ} {u : Fin l → X}

theorem shift_by_point (sub : S ⊆ E) (ha : a ∈ E) (hy : y ∈ E)
    (fresh : ¬R.Has E x) (want : R.Apart S a y) (fan : R.Fan S x y u)
    (cross : R.Interior S x a z) : ¬R.Has E z ∧ R.Fan (insert z S) a y u := by
  have tri : R.Triangle S a y x :=
    ⟨want,fun e => fresh (e.up (insert_subset ha (insert_subset hy sub)))⟩
  have far := tri.swap.rotate.not_on cross
  exact ⟨fun e => fresh (cross.swap.recover sub ha e),
    (fan.project far).change cross.project.toLink⟩

theorem Bridges.shift (aux : R.Bridges h d) (sub : S ⊆ E) (ha : a ∈ E) (hy : y ∈ E)
    (fresh : ¬R.Has E x) (want : R.Apart S a y) (fan : R.Fan S x y u)
    (room : E.card+1+h ≤ d) :
    ∃ U : List X, U.length = h+1 ∧ R.Adds E U ∧ R.Fan (U.toFinset ∪ S) a y u := by
  have le := sub.trans (subset_insert x E)
  have tri : R.Triangle S a y x :=
    ⟨want,fun e => fresh (e.up (insert_subset ha (insert_subset hy sub)))⟩
  obtain ⟨T,z,len,g,cross⟩ := aux S (insert x E) le
    ((Nat.add_le_add_right (card_insert_le x E) h).trans room) _ (mem_insert_self _ _)
    a (mem_insert_of_mem ha) tri.swap.rotate.pair
  have target := want.adds g (R.spans_of_subset le)
    (R.member (mem_insert_of_mem ha)) (R.member (mem_insert_of_mem hy))
  have keep := fan.adds g (R.spans_of_subset le)
    (R.member (mem_insert_self _ _)) (R.member (mem_insert_of_mem hy))
  have ex := g.front fresh
  obtain ⟨away,done⟩ := shift_by_point (union_subset_union (Subset.refl _) sub)
    (mem_union_right _ ha) (mem_union_right _ hy) ex.first target keep cross
  exact ⟨z::T,by simp [len],ex.drop.adjoin away,by rw [List.toFinset_cons,insert_union]; exact done⟩

theorem Bridges.move_both (aux : R.Bridges h d) (sub : S ⊆ E) (ha : a ∈ E) (hb : b ∈ E)
    (fresh : R.Apart E x y) (want : R.Apart S a b) (fan : R.Fan S x y u)
    (room : E.card+(2*h+2) ≤ d) :
    ∃ U : List X, U.length = 2*h+2 ∧ R.Adds E U ∧ R.Fan (U.toFinset ∪ S) a b u := by
  have ay : R.Apart S a y :=
    ⟨want.left,fun e => fresh.symm.left (e.up (insert_subset ha sub))⟩
  obtain ⟨L,len,g,first⟩ := aux.shift (sub.trans (subset_insert y E)) (mem_insert_of_mem ha)
    (mem_insert_self _ _) fresh.symm.right ay fan
    (by have := card_insert_le y E; omega)
  have ex := g.front fresh.symm.left
  have ba := want.symm.adds ex.drop (R.spans_of_subset sub) (R.member hb) (R.member ha)
  have size : (L.toFinset ∪ E).card+1+h ≤ d := by
    have := L.toFinset_card_le
    have := card_union_le L.toFinset E
    omega
  obtain ⟨T,n,o,last⟩ := aux.shift (union_subset_union (Subset.refl _) sub)
    (mem_union_right _ hb) (mem_union_right _ ha) ex.first ba first.swap size
  exact ⟨T ++ L,by rw [List.length_append]; omega,ex.drop.merge o,by
    rw [List.toFinset_append,union_assoc]; exact last.swap⟩

end QIso.Geometry.Rank
