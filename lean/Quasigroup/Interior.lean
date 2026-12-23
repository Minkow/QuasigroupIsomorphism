import Quasigroup.Directions

/-! Interior points of a line form a three-element circuit with the
endpoints. The two recovery directions are explicit. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X}
    {S T E : Finset X} {x y z t : X} {V : List X}

structure Interior (R : Rank X) (S : Finset X) (x y z : X) : Prop where
  on : R.Has (insert x (insert y S)) z
  first : ¬ R.Has (insert x S) z
  second : ¬ R.Has (insert y S) z

namespace Interior

theorem swap (h : R.Interior S x y z) : R.Interior S y x z :=
  ⟨by rw [insert_comm]; exact h.on,h.second,h.first⟩

theorem opposite (h : R.Interior S x y z) : ¬ R.Has (insert y S) x := by
  intro bad
  exact h.second (h.on.replace ((R.spans_of_subset (Subset.refl _)).with_point bad))

theorem endpoints (h : R.Interior S x y z) : R.Apart S x y :=
  ⟨uninsert h.opposite,h.swap.opposite⟩

theorem third (h : R.Interior S x y z) : ¬ R.Has S z := uninsert h.first

theorem rotate (h : R.Interior S x y z) : R.Interior S z y x :=
  ⟨h.on.exchange h.second,Rank.opposite h.endpoints.left h.first,h.opposite⟩

theorem project (h : R.Interior S x y z) : R.Parallel (insert z S) x y :=
  ⟨⟨by rw [insert_comm]; exact h.swap.rotate.on,
    by rw [insert_comm]; exact h.rotate.on⟩,h.rotate.first⟩

theorem change (h : R.Interior S x y z) (e : R.Link S x t) : R.Interior S t y z :=
  ⟨(e.subst_arg (subset_insert _ _)).mp h.on,mt (e.subst_arg (Subset.refl _)).mpr h.first,
    h.second⟩

theorem adds (h : R.Interior S x y z) (free : R.Adds E V) (ss : R.Spans E S)
    (hx : R.Has E x) (hy : R.Has E y) : R.Interior (V.toFinset ∪ S) x y z := by
  have hz := h.on.replace ((ss.with_point hy).with_point hx)
  exact ⟨h.on.up (insert_subset_insert _ (insert_subset_insert _ subset_union_right)),
    ((show R.Apart S x z from ⟨h.endpoints.left,h.first⟩).adds free ss hx hz).right,
    ((show R.Apart S y z from ⟨h.endpoints.symm.left,h.second⟩).adds free ss hy hz).right⟩

end Interior

@[simp] theorem cut_interior :
    (R.cut S).Interior T x y z ↔ R.Interior (T ∪ S) x y z := by
  constructor <;> rintro ⟨e,f,g⟩ <;> exact ⟨by simpa using e,by simpa using f,by simpa using g⟩

structure Triangle (R : Rank X) (S : Finset X) (x y t : X) : Prop where
  pair : R.Apart S x y
  apex : ¬R.Has (insert x (insert y S)) t

namespace Triangle

theorem swap (h : R.Triangle S x y t) : R.Triangle S y x t :=
  ⟨h.pair.symm,by rw [insert_comm]; exact h.apex⟩

theorem rotate (h : R.Triangle S x y t) : R.Triangle S t y x :=
  ⟨(show R.Apart S y t from ⟨h.pair.symm.left,uninsert h.apex⟩).symm,
   Rank.opposite h.pair.symm.right h.apex⟩

theorem not_on (h : R.Triangle S x y t) (z' : R.Interior S x y z) :
    ¬ R.Has (insert x (insert t S)) z := by
  rw [insert_comm]
  exact mt (clear h.apex (R.spans_of_subset (insert_subset_insert _ (subset_insert _ _)))
    z'.on).mp z'.first

theorem adds (h : R.Triangle S x y t) (free : R.Adds E V) (ss : R.Spans E S)
    (hx : R.Has E x) (hy : R.Has E y) (ht : R.Has E t) :
    R.Triangle (V.toFinset ∪ S) x y t := by
  refine ⟨h.pair.adds free ss hx hy,?_⟩
  rw [← union_insert,← union_insert]
  exact mt (free.persist ((ss.with_point hy).with_point hx) ht).mp h.apex

/-- The two original interiors were distinct before identifying the
endpoints. Otherwise t and the first pair would already recover y. -/
theorem separate {u v : X} (h : R.Triangle S x y t)
    (a : R.Interior S x t u) (b : R.Interior S y t v) : R.Apart S u v := by
  refine ⟨a.third,?_⟩
  intro bad
  have span := R.spans_of_subset (show insert t S ⊆ insert x (insert t S) from subset_insert _ _)
  have hv := bad.replace ((span.down (subset_insert t S)).with_point a.on)
  have he := h.swap.rotate.apex
  rw [insert_comm] at he
  exact he (b.rotate.on.replace (span.with_point hv))

theorem crossed {u v : X} (h : R.Triangle S x y t)
    (a : R.Interior S x t u) (b : R.Interior S y t v) (c : R.Interior S x y z)
    (hit : R.Link (insert z S) u v) : R.Interior S u v z := by
  have au : ¬ R.Has (insert u S) z := fun e => h.not_on c
    (e.replace ((R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _))).with_point a.on))
  have bv : ¬ R.Has (insert v S) z := fun e => h.swap.not_on c.swap
    (e.replace ((R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _))).with_point b.on))
  have dep := hit.xy
  rw [insert_comm] at dep
  exact ⟨by rw [insert_comm]; exact dep.exchange (h.separate a b).right,au,bv⟩

end Triangle
end QIso.Geometry.Rank
