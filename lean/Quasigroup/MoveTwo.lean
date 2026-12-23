import Quasigroup.TwoLines

/-! The rank-two replacement step. None of the temporary contracted
points U is charged to the output list. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] {R : Rank X}
    {S E P : Finset X} {x y z t u v : X} {T U : List X} {K h M l : ℕ}

def Move (R : Rank X) (S E P : Finset X) (U : List X) (z : X) (k : ℕ) : Prop :=
  ∃ (V : List X) (v : X), V.length ≤ k ∧ R.Adds E V ∧
    R.Has (P ∪ (V.toFinset ∪ S)) v ∧ R.Parallel (U.toFinset ∪ (V.toFinset ∪ S)) z v

theorem Move.expand {k k' : ℕ} {P' : Finset X}
    (h : R.Move S E P U z k) (inc : P ⊆ P') (le : k ≤ k') : R.Move S E P' U z k' := by
  obtain ⟨V,v,b,f,a,e⟩ := h
  exact ⟨V,v,b.trans le,f,a.up (union_subset_union inc (Subset.refl _)),e⟩

theorem Move.trivial {k : ℕ} (hx : x ∈ P) (e : R.Parallel (U.toFinset ∪ S) z x) :
    R.Move S E P U z k := by
  exact ⟨[],x,Nat.zero_le _,adds_nil _ _,R.member (mem_union_left _ hx),by simpa using e⟩

theorem Adds.front (free : R.Adds (insert t E) T) (away : ¬ R.Has E t) :
    R.Adds E (t :: T) := by
  exact (Rank.Adds.merge (adds_one.mpr away) (W := T) (by simpa using free)).swap

theorem Adds.enlarge (fresh : R.Adds (insert x (insert y S)) U)
    (se : S ⊆ E) (ue : U.toFinset ⊆ E) (hx : x ∈ E) (hy : y ∈ E)
    (away : ¬ R.Has E t) (free : R.Adds (insert t E) T) :
    R.Adds (insert x (insert y (insert t S))) (T ++ U) := by
  have f := fresh.adjoin (a := t) (fun e => away
    (e.up (union_subset ue (insert_subset hx (insert_subset hy se)))))
  have g := f.drop_keep
  rw [insert_comm t x,insert_comm t y] at g
  refine g.merge (free.weaken (union_subset (ue.trans (subset_insert _ _)) ?_))
  exact insert_subset (mem_insert_of_mem hx)
    (insert_subset (mem_insert_of_mem hy) (insert_subset_insert _ se))

theorem Interior.recover (a : R.Interior S x t u) (ss : S ⊆ E) (hx : x ∈ E) (hu : R.Has E u) :
    R.Has E t :=
  a.swap.rotate.on.replace (((R.spans_of_subset ss).with_point (R.member hx)).with_point hu)

theorem finish_two (se : S ⊆ E) (hx : x ∈ E) (len : T.length ≤ 2*h)
    (free : R.Adds (insert t E) T) (away : ¬ R.Has E t)
    (a : R.Interior (T.toFinset ∪ S) x t u) (b : R.Interior (T.toFinset ∪ S) y t v)
    (c : R.Interior (U.toFinset ∪ (T.toFinset ∪ S)) u v z) :
    R.Move S E {x,y} U z (2*h+1) := by
  have g := free.front away
  have fu : ¬ R.Has (T.toFinset ∪ E) u := fun e =>
    g.first (a.recover (union_subset_union (Subset.refl _) se) (mem_union_right _ hx) e)
  refine ⟨u::T,v,by rw [List.length_cons]; omega,g.drop.adjoin fu,?_⟩
  rw [List.toFinset_cons,insert_union u]
  refine ⟨?_,by rw [union_insert]; exact c.rotate.project⟩
  let Z := ({x,y} : Finset X) ∪ insert u (T.toFinset ∪ S)
  have sub : T.toFinset ∪ S ⊆ Z := (subset_insert _ _).trans subset_union_right
  have ft := a.recover sub (by simp [Z]) (R.member (by simp [Z]))
  exact b.on.replace (((R.spans_of_subset sub).with_point ft).with_point
    (R.member (by simp [Z])))

variable [Fintype X]

theorem move_two (wide : R.Wide h K M l) (narrow : R.Narrow K l) (hl : 0 < l)
    (space : M < R.r univ)
    (se : S ⊆ E) (ue : U.toFinset ⊆ E) (hx : x ∈ E) (hy : y ∈ E)
    (fit : S.card + U.length + (2*h+1) ≤ K) (cap : E.card+1+h ≤ M)
    (fresh : R.Adds (insert x (insert y S)) U)
    (c : R.Interior (U.toFinset ∪ S) x y z) :
    R.Move S E {x,y} U z (2*h+1) := by
  obtain ⟨t,_,away⟩ := R.large le_rfl (show E.card < R.r univ by omega)
  have tri : R.Triangle S x y t := ⟨c.endpoints.mono subset_union_right,
    fun bad => away (bad.up (insert_subset hx (insert_subset hy se)))⟩
  obtain ⟨T,u,v,len,free,a,b⟩ := wide.two se hx hy (by omega) cap tri.pair away
  have both := fresh.enlarge se ue hx hy away free
  obtain ⟨tr,cz,xt,yt⟩ := tri.projected both a b c
  have cost : (U.toFinset ∪ (T.toFinset ∪ S)).card + 1 ≤ K := by
    have := card_union_le T.toFinset S
    have := card_union_le U.toFinset (T.toFinset ∪ S)
    have := U.toFinset_card_le
    have := T.toFinset_card_le
    omega
  obtain ⟨i,j,hit⟩ := tr.witness cz xt yt narrow cost hl
  exact finish_two se hx len free away (a.inner i) (b.inner j) hit

end QIso.Geometry.Rank
