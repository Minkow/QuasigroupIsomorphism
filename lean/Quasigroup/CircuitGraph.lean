import Quasigroup.CircuitLine

/-! The graph includes parallel edges. A vertex of a nonparallel
circuit passes the existence of an independent neighbour across any edge. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {x y z : X} {k : ℕ} {C : Finset X}

def Edge (R : Rank X) (k : ℕ) (x y : X) :=
  x ≠ y ∧ ∃ C : Finset X, R.Circuit C ∧ x ∈ C ∧ y ∈ C ∧ C.card ≤ k

def Neighbor (R : Rank X) (k : ℕ) (x y : X) := R.Edge k x y ∧ R.Apart ∅ x y

theorem Edge.symm (e : R.Edge k x y) : R.Edge k y x := by
  obtain ⟨ne,C,h,a,b,c⟩ := e
  exact ⟨ne.symm,C,h,b,a,c⟩

theorem Circuit.live (c : R.Circuit C) (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) : ¬R.Has ∅ x := by
  apply c.not_loop hx
  have bound := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair ne] at bound
  omega

theorem Edge.live (e : R.Edge k x y) : ¬R.Has ∅ x := by
  obtain ⟨ne,_,c,a,b,_⟩ := e
  exact c.live a b ne

theorem Edge.pair_circuit (e : R.Edge k x y) (small : ¬R.Apart ∅ x y) :
    R.Circuit {x,y} := by
  obtain ⟨ne,C,c,a,b,_⟩ := e
  have le : C.card ≤ 2 := le_of_not_gt fun len => small (c.pair a b ne len)
  have sub := insert_subset a (singleton_subset_iff.mpr b)
  rwa [eq_of_subset_of_card_le sub (le.trans_eq (card_pair ne).symm)]

theorem Edge.parallel (e : R.Edge k x y) (small : ¬R.Apart ∅ x y) : R.Parallel ∅ x y :=
  (parallel_of_dep (show R.Has (insert x ∅) y from by_contra fun h => small ⟨e.live,h⟩)
    e.symm.live).symm

theorem Edge.inherit_neighbor (e : R.Edge k x y) (p : R.Neighbor k x z) :
    ∃ v, R.Neighbor k y v := by
  by_cases f : R.Apart ∅ x y
  · exact ⟨x,e.symm,f.symm⟩
  have xy := e.parallel f
  have yz : R.Apart ∅ y z := ⟨xy.other,mt (xy.toLink.subst_arg (Subset.refl _)).mpr p.2.right⟩
  obtain ⟨xz,A,c,ax,az,cap⟩ := p.1
  have out : z ∉ ({x,y} : Finset X) := by simp [xz.symm,yz.ne.symm]
  obtain ⟨T,ct,tz,sub,w,tw,wa⟩ :=
    c.eliminate (e.pair_circuit f) az out ax (mem_insert_self _ _)
  have wy : w = y := by
    have m := (mem_union.mp (mem_of_mem_erase (sub tw))).resolve_left wa
    exact mem_singleton.mp ((mem_insert.mp m).resolve_left fun q => wa (q.symm ▸ ax))
  have eq : A ∪ ({x,y} : Finset X) = insert y A := by
    rw [union_insert,union_singleton,insert_eq_of_mem (mem_insert_of_mem ax)]
  have bound := card_le_card sub
  rw [eq] at bound
  have g := card_erase_add_one (show x ∈ insert y A from mem_insert_of_mem ax)
  have := card_insert_le y A
  exact ⟨z,⟨yz.ne,T,ct,wy ▸ tw,tz,by omega⟩,yz⟩

theorem direction_or_edge (live : ¬R.Has ∅ x) (inside : R.Has C x)
    (size : C.card + 1 ≤ k) :
    (∃ y ∈ C, R.Link ∅ x y) ∨ (∃ y ∈ C, R.Neighbor k x y) := by
  by_cases inC : x ∈ C
  · exact Or.inl ⟨x,inC,Link.refl _ _ _⟩
  obtain ⟨T,c,xt,sub⟩ := circuit_from inC inside
  have has : (T.erase x).Nonempty := by
    by_contra bad
    have g := c.close xt
    rw [not_nonempty_iff_eq_empty.mp bad] at g
    exact live g
  obtain ⟨y,hy⟩ := has
  obtain ⟨ne,yt⟩ := mem_erase.mp hy
  have yc := (mem_insert.mp (sub yt)).resolve_left ne
  have e : R.Edge k x y :=
    ⟨ne.symm,T,c,xt,yt,(card_le_card sub).trans ((card_insert_le _ _).trans size)⟩
  by_cases p : R.Apart ∅ x y
  · exact Or.inr ⟨y,yc,e,p⟩
  exact Or.inl ⟨y,yc,(e.parallel p).toLink⟩

end QIso.Geometry.Rank
