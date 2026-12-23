import Quasigroup.FixedEnds

/-! A line is counted by nonloop parallel classes. The endpoint
directions contribute exactly two, even after contraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Function Prefix
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {S : Finset X}
    {x y z : X} {l : ℕ} {u : Fin l → X}

def onLine (R : Rank X) (S : Finset X) (x y : X) :=
  univ.filter fun z => ¬ R.Has S z ∧ R.Has (insert x (insert y S)) z

def lineLabels (R : Rank X) (S : Finset X) (x y : X) :=
  (R.onLine S x y).image (R.direction S)

theorem mem_line : z ∈ R.onLine S x y ↔ ¬R.Has S z ∧ R.Has (insert x (insert y S)) z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem Apart.partition (p : R.Apart S x y) :
    R.lineLabels S x y =
      insert (R.direction S x) (insert (R.direction S y) (R.interiors S x y)) := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨nz,on'⟩ := mem_line.mp ha
    by_cases e : R.Has (insert x S) a
    · exact mem_insert.mpr (Or.inl (direction_iff.mpr (parallel_of_dep e nz).toLink))
    by_cases f : R.Has (insert y S) a
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (direction_iff.mpr (parallel_of_dep f nz).toLink)))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,on',e,f⟩)))
  apply insert_subset (mem_image_of_mem _ (mem_line.mpr ⟨p.left,R.member (mem_insert_self _ _)⟩))
  apply insert_subset (mem_image_of_mem _ (mem_line.mpr
    ⟨p.symm.left,R.member (mem_insert_of_mem (mem_insert_self _ _))⟩))
  apply image_mono
  intro a ha
  have hz := (mem_filter.mp ha).2
  exact mem_line.mpr ⟨hz.third,hz.on⟩

theorem Apart.line_size (p : R.Apart S x y) :
    (R.lineLabels S x y).card = (R.interiors S x y).card+2 := by
  have e : R.direction S y ∉ R.interiors S x y := by
    intro h
    obtain ⟨a,ha,dep⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2.second (direction_iff.mp dep).yx
  have f : R.direction S x ∉ insert (R.direction S y) (R.interiors S x y) := by
    intro h
    obtain ⟨a,ha,dep⟩ := mem_image.mp ((mem_insert.mp h).resolve_left p.distinct)
    exact (mem_filter.mp ha).2.first (direction_iff.mp dep).yx
  rw [p.partition,card_insert_of_notMem f,card_insert_of_notMem e]

theorem fan_iff : (∃ u : Fin l → X, R.Fan S x y u) ↔ l ≤ (R.interiors S x y).card := by
  constructor
  · rintro ⟨u,fan⟩
    have e := card_le_card fan.subset
    rwa [card_image_of_injective _ fan.labels,card_univ,Fintype.card_fin] at e
  intro bound
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Fin l) (β := ↥(R.interiors S x y))
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact bound)
  choose u good eq using fun j => mem_image.mp (f j).property
  have a (j) : R.Interior S x y (u j) := (mem_filter.mp (good j)).2
  refine ⟨u,a,fun j k ne => ⟨(a j).third,fun e => ne (f.injective (Subtype.ext ?_))⟩⟩
  rw [← eq j,← eq k]
  exact direction_iff.mpr (parallel_of_dep e (a k).third).symm.toLink

theorem Apart.threshold (p : R.Apart S x y) :
    (∃ u : Fin l → X, R.Fan S x y u) ↔ l+2 ≤ (R.lineLabels S x y).card := by
  rw [fan_iff,p.line_size,Nat.add_le_add_iff_right]

theorem line_cap (R : Rank X) (S : Finset X) (x y : X) :
    (R.lineLabels S x y).card ≤ tally (R.Has (insert x (insert y S))) :=
  card_image_le.trans (card_le_card fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_line.mp h).2⟩)

theorem line_transversal (R : Rank X) (S : Finset X) (x y : X) :
    ∃ L ⊆ R.onLine S x y, L.card = (R.lineLabels S x y).card ∧
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R.Apart S a b := by
  have onto : Set.SurjOn (R.direction S) ↑(R.onLine S x y) ↑(R.lineLabels S x y) := by
    rw [lineLabels,coe_image]
    exact Set.Subset.rfl
  obtain ⟨L,sub,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  refine ⟨L,coe_subset.mp sub,(card_image_iff.mpr inj).symm.trans (congrArg card eq),?_⟩
  intro a ha b hb diff
  have nz := (mem_line.mp (sub hb)).1
  exact ⟨(mem_line.mp (sub ha)).1,fun e => diff (inj ha hb
    (direction_iff.mpr (parallel_of_dep e nz).symm.toLink))⟩

end QIso.Geometry.Rank
