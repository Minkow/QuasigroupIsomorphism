import Quasigroup.LabelledWalk

/-! Removing edges from a path whose endpoint lies in the base.
The side data can include an entire second path and a closing edge. -/
set_option autoImplicit false
namespace QIso.Geometry.Walk
open Finset Term
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {S : Finset A} {l : List (A × A)} {b : A}
    {D : Finset (Term A)}

theorem peel (h : P.points.Adds S (verts l)) (hb : b ∈ S) (ls : (letters l).toFinset ⊆ S)
    (d : ∀ t ∈ D, Uses S t) : P.R.CanPeel (walk l b) D := by
  induction l with
  | nil =>
    intro U sub ne
    exact False.elim (not_nonempty_iff_eq_empty.mpr (subset_empty.mp sub) ne)
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    rw [letters_cons,List.toFinset_cons,insert_subset_iff] at ls
    rw [verts_cons] at h
    intro U sub ne
    rw [walk] at sub
    let e := edge a (entry l b) v
    by_cases he : e ∈ U
    · let M := (verts l).toFinset ∪ S
      have s : S ⊆ M := subset_union_right
      have vs : (verts l).toFinset ⊆ M := subset_union_left
      have supp : ∀ t ∈ walk l b ∪ D, Uses M t := by
        intro t ht
        rcases mem_union.mp ht with q|q
        · exact uses vs (ls.2.trans s) (s hb) t q
        · exact (d t q).up s
      obtain ⟨t,E,inc,gain,recover⟩ :=
        P.leaf h.first (entry_mem vs (s hb)) (s ls.1) supp
      exact ⟨e,he,t,E,(union_subset_union
        ((erase_subset_erase e sub).trans (erase_insert_subset _ _)) (Subset.refl _)).trans inc,
        gain,recover⟩
    apply ih h.drop ls.2 U _ ne
    intro t ht
    rcases mem_insert.mp (sub ht) with rfl|ht'
    · exact False.elim (he ht)
    · exact ht'

theorem rank_add (h : P.points.Adds S (verts l)) (hb : b ∈ S)
    (ls : (letters l).toFinset ⊆ S) (d : ∀ t ∈ D, Uses S t) :
    P.R.r (walk l b ∪ D) = l.length + P.R.r D := by
  rw [P.R.peel _ _ (peel h hb ls d),size h]

theorem rank_full (h : P.points.Adds S (verts l)) (hb : b ∈ S)
    (ls : (letters l).toFinset ⊆ S) : P.R.r (walk l b) = l.length := by
  simpa using rank_add (P := P) (D := ∅) h hb ls (by simp)

theorem splice {a v w : A} (h : Good P ((a,v)::(b,w)::l)) :
    P.R.r (cycle ((a,v)::(b,w)::l)) =
      P.R.r (insert (pair a (entry l a) v w) (walk l a)) + 1 := by
  simp only [Good,letters_cons,verts_cons,List.toFinset_cons] at h
  have f := (h.perm (List.Perm.swap _ _ _)).first
  rw [List.toFinset_cons] at f
  let M := insert a (verts l).toFinset ∪ insert v (insert w (letters l).toFinset)
  have vs : (verts l).toFinset ⊆ M := (subset_insert _ _).trans subset_union_left
  have ls : (letters l).toFinset ⊆ M :=
    ((subset_insert _ _).trans (subset_insert _ _)).trans subset_union_right
  have ha : a ∈ M := by simp [M]
  exact P.splice f ha (entry_mem vs ha) (by simp [M] : v ∈ M) (by simp [M] : w ∈ M)
    (uses vs ls ha)

theorem single {a v : A} : Dep P [(a,v)] ↔ v = 0 := by
  simp [Dep,cycle,walk,entry,Nat.lt_one_iff,P.edge_null]

theorem two {a v w : A} (h : Good P [(a,v),(b,-w)]) :
    Dep P [(a,v),(b,-w)] ↔ v = w := by
  rw [Dep,splice h]
  simp [entry,walk]
  rw [← P.pair_null a v w]
  omega

theorem merge_zero {a v : A} (h : Good P ((a,v)::(b,0)::l)) :
    Dep P ((a,v)::(b,0)::l) ↔ Dep P ((a,v)::l) := by
  rw [Dep,Dep,splice h,P.zero_pair,gap (l := l)]
  simp

theorem merge_sum {a v w t : A} (h : Good P ((a,v)::(b,w)::l)) (eq : P.plus v w t) :
    Dep P ((a,v)::(b,w)::l) ↔ Dep P ((a,t)::l) := by
  rw [Dep,Dep,splice h,P.add_pair _ _ _ _ _ eq,gap (l := l)]
  simp

end QIso.Geometry.Walk
