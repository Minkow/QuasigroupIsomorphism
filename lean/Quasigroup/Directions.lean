import Quasigroup.Contraction

/-! Nonloop directions and replacement in an arbitrary contraction. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X}
    {S T E : Finset X} {x y z w : X} {V : List X}

structure Link (R : Rank X) (S : Finset X) (x y : X) : Prop where
  xy : R.Has (insert x S) y
  yx : R.Has (insert y S) x

structure Parallel (R : Rank X) (S : Finset X) (x y : X) : Prop extends R.Link S x y where
  nonzero : ¬R.Has S x

def direction (R : Rank X) (S : Finset X) (x : X) := {y | R.Has (insert x S) y}

theorem Link.refl (R : Rank X) (S : Finset X) (x : X) : R.Link S x x :=
  ⟨R.member (mem_insert_self _ _),R.member (mem_insert_self _ _)⟩

theorem Link.symm (h : R.Link S x y) : R.Link S y x := ⟨h.yx,h.xy⟩

theorem Link.up (h : R.Link S x y) (le : S ⊆ T) : R.Link T x y :=
  ⟨h.xy.up (insert_subset_insert _ le),h.yx.up (insert_subset_insert _ le)⟩

theorem Link.test (h : R.Link S x y) (le : S ⊆ T) : R.Has T x ↔ R.Has T y :=
  ⟨fun hx => h.xy.replace ((R.spans_of_subset le).with_point hx),
   fun hy => h.yx.replace ((R.spans_of_subset le).with_point hy)⟩

theorem Link.subst_arg (h : R.Link S x y) (le : S ⊆ T) :
    R.Has (insert x T) w ↔ R.Has (insert y T) w :=
  ⟨fun hx => hx.replace ((R.spans_of_subset (subset_insert _ _)).with_point (h.up le).yx),
   fun hy => hy.replace ((R.spans_of_subset (subset_insert _ _)).with_point (h.up le).xy)⟩

theorem Link.trans (h : R.Link S x y) (k : R.Link S y z) : R.Link S x z :=
  ⟨(h.subst_arg (Subset.refl _)).mpr k.xy,(k.subst_arg (Subset.refl _)).mp h.yx⟩

theorem direction_iff : R.direction S x = R.direction S y ↔ R.Link S x y := by
  constructor
  · intro eq
    constructor
    · change y ∈ R.direction S x
      rw [eq]
      exact R.member (mem_insert_self _ _)
    · change x ∈ R.direction S y
      rw [← eq]
      exact R.member (mem_insert_self _ _)
  · intro h
    exact Set.ext fun _ => h.subst_arg (Subset.refl _)

theorem Link.drop (h : R.Link (V.toFinset ∪ S) x y)
    (free : R.Adds E V) (ss : R.Spans E S) (hx : R.Has E x) (hy : R.Has E y) :
    R.Link S x y := by
  have e := h.xy
  have f := h.yx
  rw [← union_insert] at e f
  exact ⟨(free.persist (ss.with_point hx) hy).mp e,(free.persist (ss.with_point hy) hx).mp f⟩

theorem Parallel.other (h : R.Parallel S x y) : ¬R.Has S y :=
  mt (h.toLink.test (Subset.refl _)).mpr h.nonzero

theorem Parallel.symm (h : R.Parallel S x y) : R.Parallel S y x :=
  ⟨h.toLink.symm,h.other⟩

theorem Parallel.trans (h : R.Parallel S x y) (k : R.Parallel S y z) : R.Parallel S x z :=
  ⟨h.toLink.trans k.toLink,h.nonzero⟩

theorem parallel_of_dep (h : R.Has (insert x S) y) (hy : ¬R.Has S y) :
    R.Parallel S y x := ⟨⟨h.exchange hy,h⟩,hy⟩

theorem Parallel.adds (h : R.Parallel S x y) (free : R.Adds E V) (ss : R.Spans E S)
    (hx : R.Has E x) : R.Parallel (V.toFinset ∪ S) x y :=
  ⟨h.toLink.up subset_union_right,mt (free.persist ss hx).mp h.nonzero⟩

structure Apart (R : Rank X) (S : Finset X) (x y : X) : Prop where
  left : ¬R.Has S x
  right : ¬R.Has (insert x S) y

theorem Apart.symm (h : R.Apart S x y) : R.Apart S y x :=
  ⟨uninsert h.right,opposite h.left h.right⟩

theorem Apart.distinct (h : R.Apart S x y) : R.direction S x ≠ R.direction S y :=
  fun eq => h.right (direction_iff.mp eq).xy

theorem Apart.mono (h : R.Apart T x y) (le : S ⊆ T) : R.Apart S x y :=
  ⟨fun e => h.left (e.up le),fun e => h.right (e.up (insert_subset_insert _ le))⟩

theorem Apart.adds (h : R.Apart S x y) (free : R.Adds E V)
    (ss : R.Spans E S) (hx : R.Has E x) (hy : R.Has E y) :
    R.Apart (V.toFinset ∪ S) x y :=
  ⟨mt (free.persist ss hx).mp h.left,by
    rw [← union_insert]
    exact mt (free.persist (ss.with_point hx) hy).mp h.right⟩

theorem Apart.rank (h : R.Apart S x y) : R.r (insert y (insert x S)) = R.r S + 2 := by
  rw [gain h.right,gain h.left]

theorem apart_iff : R.Apart S x y ↔ R.r (insert y (insert x S)) = R.r S + 2 := by
  refine ⟨Apart.rank,fun eq => ?_⟩
  have := R.one_more S x
  have := R.one_more (insert x S) y
  constructor <;> unfold Has <;> omega

@[simp] theorem cut_apart : (R.cut S).Apart T x y ↔ R.Apart (T ∪ S) x y := by
  rw [apart_iff,apart_iff,← Nat.add_right_cancel_iff (n := R.r S),cut_rank,insert_union,
    insert_union,add_right_comm _ 2,cut_rank]

@[simp] theorem cut_link : (R.cut S).Link T x y ↔ R.Link (T ∪ S) x y := by
  constructor <;> rintro ⟨e,f⟩ <;> exact ⟨by simpa using e,by simpa using f⟩

@[simp] theorem cut_parallel : (R.cut S).Parallel T x y ↔ R.Parallel (T ∪ S) x y := by
  constructor <;> rintro ⟨e,f⟩ <;> exact ⟨by simpa using e,by simpa using f⟩

end QIso.Geometry.Rank
