import Quasigroup.Interior

/-! A family of pairwise distinct interior directions. After contracting
a third point, two such families become subsets of a single line. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Function
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X}
    {S T E : Finset X} {x y z t : X} {V : List X} {l : ℕ} {u v : Fin l → X}

structure Fan (R : Rank X) (S : Finset X) (x y : X) (u : Fin l → X) : Prop where
  inner : ∀ i, R.Interior S x y (u i)
  apart : ∀ i j, i ≠ j → R.Apart S (u i) (u j)

namespace Fan

theorem labels (h : R.Fan S x y u) : Injective (R.direction S ∘ u) :=
  fun i j e => by_contra fun bad => (h.apart i j bad).distinct e

theorem change (h : R.Fan S x y u) (e : R.Link S x z) : R.Fan S z y u :=
  ⟨fun i => (h.inner i).change e,h.apart⟩

theorem swap (h : R.Fan S x y u) : R.Fan S y x u := ⟨fun i => (h.inner i).swap,h.apart⟩

theorem adds (h : R.Fan S x y u) (free : R.Adds E V) (ss : R.Spans E S)
    (hx : R.Has E x) (hy : R.Has E y) : R.Fan (V.toFinset ∪ S) x y u := by
  have e (i) := (h.inner i).on.replace ((ss.with_point hy).with_point hx)
  exact ⟨fun i => (h.inner i).adds free ss hx hy,
    fun i j ne => (h.apart i j ne).adds free ss (e i) (e j)⟩

theorem project (h : R.Fan S x y u) (away : ¬R.Has (insert x (insert y S)) z) :
    R.Fan (insert z S) x y u := by
  simpa using h.adds (adds_one.mpr away)
    (R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _)))
    (R.member (mem_insert_self _ _)) (R.member (mem_insert_of_mem (mem_insert_self _ _)))

end Fan

variable [Fintype X]

def interiors (R : Rank X) (S : Finset X) (x y : X) :=
  (univ.filter (R.Interior S x y)).image (R.direction S)

theorem Fan.subset (h : R.Fan S x y u) :
    univ.image (R.direction S ∘ u) ⊆ R.interiors S x y :=
  image_subset_iff.mpr (fun i _ => mem_image.mpr
    ⟨u i,mem_filter.mpr ⟨mem_univ _,h.inner i⟩,rfl⟩)

def Narrow (R : Rank X) (K l : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ K → ∀ x y, R.Apart S x y → 2*(R.interiors S x y).card ≤ 3*l

def Wide (R : Rank X) (h K M l : ℕ) : Prop :=
  ∀ S E : Finset X, S ⊆ E → S.card+h ≤ K → E.card ≤ M → ∀ x ∈ E, ∀ y ∈ E,
    R.Apart S x y → ∃ (V : List X) (u : Fin l → X), V.length ≤ h ∧ R.Adds E V ∧
      R.Fan (V.toFinset ∪ S) x y u

variable {K M : ℕ}

theorem Triangle.common (tri : R.Triangle S x y t) (c : R.Interior S x y z)
    (a : R.Fan S x t u) (b : R.Fan S y t v)
    (narrow : R.Narrow K l) (room : S.card + 1 ≤ K) :
    let p := R.direction (insert z S) ∘ u
    let q := R.direction (insert z S) ∘ v
    Injective p ∧ Injective q ∧ 2*(univ.image p ∪ univ.image q).card ≤ 3*l := by
  have h := a.project (tri.not_on c)
  have g := (b.project (tri.swap.not_on c.swap)).change c.project.symm.toLink
  refine ⟨h.labels,g.labels,?_⟩
  apply (Nat.mul_le_mul_left 2 (card_le_card (union_subset h.subset g.subset))).trans
  apply narrow _ ((card_insert_le _ _).trans room)
  have xt : R.Apart S x t := ⟨tri.pair.left,uninsert tri.swap.apex⟩
  simpa using xt.adds (adds_one.mpr (tri.not_on c))
    (R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _)))
    (R.member (mem_insert_self _ _)) (R.member (mem_insert_of_mem (mem_insert_self _ _)))

theorem Triangle.witness (tri : R.Triangle S x y t) (c : R.Interior S x y z)
    (a : R.Fan S x t u) (b : R.Fan S y t v)
    (narrow : R.Narrow K l) (room : S.card + 1 ≤ K) (hl : 0 < l) :
    ∃ i j, R.Interior S (u i) (v j) z := by
  obtain ⟨hu,hv,count⟩ := tri.common c a b narrow room
  have lo := coincidences hu hv count
  obtain ⟨⟨i,j⟩,hit⟩ := card_pos.mp (by omega :
    0 < (hits (R.direction (insert z S) ∘ u) (R.direction (insert z S) ∘ v)).card)
  exact ⟨i,j,tri.crossed (a.inner i) (b.inner j) c
    (direction_iff.mp (mem_filter.mp hit).2)⟩

end QIso.Geometry.Rank
