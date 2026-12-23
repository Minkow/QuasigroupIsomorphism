import Quasigroup.ClosingEdge

/-! Construction of the common-chord diagram from the six-letter charts.
In particular the existence of a circuit with two prescribed deletions
is no longer a hypothesis. -/
set_option autoImplicit false
namespace QIso.Geometry
open Finset Walk Term
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {l k : List (A × A)} {a b v w : A} {s : ℕ}

namespace Walk

theorem break_at_first (g : Good P (((a,v)::l) ++ (b,w)::k)) :
    let U := walk ((a,v)::l) b
    let V := walk ((b,w)::k) a
    let t := edge b a 0
    let e := edge a (entry l b) v
    t ∉ U ∧ P.R.r U = U.card ∧ P.R.r (insert t (U.erase e)) = U.card ∧
      P.R.CanPeel (U.erase e) (insert t V) := by
  dsimp only
  let S := (verts ((b,w)::k)).toFinset ∪ (letters (((a,v)::l) ++ (b,w)::k)).toFinset
  have f : P.points.Adds S (a :: verts l) := g.left
  have hb : b ∈ S := mem_union_left _ (by simp)
  have ls : (letters ((a,v)::l)).toFinset ⊆ S := by
    unfold S
    rw [letters_append,List.toFinset_append]
    exact subset_union_left.trans subset_union_right
  have absent : edge b a 0 ∉ walk ((a,v)::l) b := fun e => f.avoids (origin e) hb
  have zero : P.R.r {edge b a 0} = 1 := by
    rw [show ({edge b a 0} : Finset (Term A)) = insert (edge b a 0) ∅ by rfl,
      P.reverse_edge]
    exact P.zero_chord (fun h => f.first (h.up (singleton_subset_iff.mpr (mem_union_right _ hb))))
  have le := size (l := (a,v)::l) f b
  refine ⟨absent,(rank_full (P := P) (l := (a,v)::l) f hb ls).trans le.symm,?_⟩
  rw [le,walk,erase_insert (notmem f _ _ _)]
  let M := insert 0 (insert a S)
  have hS : S ⊆ M := (subset_insert _ _).trans (subset_insert _ _)
  have ha : a ∈ M := by simp [M]
  have tail : P.points.Adds M (verts l) := Atlas.extra_zero f.drop_keep
  rw [letters_cons,List.toFinset_cons,insert_subset_iff] at ls
  have data : Uses M (edge b a 0) := ⟨hS hb,ha,mem_insert_self _ _⟩
  constructor
  · rw [← singleton_union,union_comm,rank_add tail (hS hb) (ls.2.trans hS)
      (by simpa using data),zero,List.length_cons]
  · apply peel tail (hS hb) (ls.2.trans hS)
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact data
    · have aux : (letters ((b,w)::k)).toFinset ⊆ S := by
        unfold S
        rw [letters_append,List.toFinset_append]
        exact subset_union_right.trans subset_union_right
      exact uses (subset_union_left.trans hS) (aux.trans hS) ha t ht

end Walk

namespace Atlas

theorem diagram (room : P.Room s) (x y : Multiset A)
    (hx : x ≠ 0) (hy : y ≠ 0) (fit : x.card + y.card ≤ 100*s) (pass : P.Z x) :
    ∃ C : ChordDataOn (Term A) x.card y.card,
      (P.Z (x+y) ↔ C.R.r (C.P ∪ C.Q) < x.card + y.card) ∧
      (P.Z y ↔ C.R.r (insert C.b C.Q) < y.card + 1) := by
  obtain ⟨l,k,g,rfl,rfl⟩ := lift_pair room x y fit
  rcases l with _|⟨⟨a,v⟩,l⟩
  · exact (hx rfl).elim
  rcases k with _|⟨⟨b,w⟩,k⟩
  · exact (hy rfl).elim
  simp only [word_card] at fit
  rw [word_card,word_card]
  have g' := (good_rot _ _ _).mp g
  obtain ⟨absent,path,broken,finish⟩ := break_at_first g
  have h₁ := size (l := (a,v)::l) g.left b
  have h₂ := size (l := (b,w)::k) g'.left a
  have dep := (close_test room (by omega) g).mp pass
  have back := close_test room (by omega) g'
  rw [P.reverse_edge a b] at back
  exact ⟨⟨P.R,walk ((a,v)::l) b,walk ((b,w)::k) a,edge b a 0,edge a (entry l b) v,h₁,h₂,mem_insert_self _ _,absent,path,broken,
    by rwa [card_insert_of_notMem absent,h₁],finish⟩,joint_test room fit g,back⟩

def toTest (room : P.Room s) (hs : 0 < s) : Test A s where
  Z := P.Z
  empty := P.empty
  opposite := fun a => (test_two room hs a a).mpr rfl
  chart := by
    intro x y hx hy fit pass
    obtain ⟨C,h⟩ := diagram room x y hx hy fit pass
    exact ⟨Term A,inferInstance,C,h⟩

theorem cancel (room : P.Room s) (hs : 0 < s) (x y : Multiset A)
    (fit : x.card + y.card ≤ 100*s) (pass : P.Z x) :
    P.Z (x+y) ↔ P.Z y :=
  (toTest room hs).remove_zero pass fit

end Atlas
end QIso.Geometry
