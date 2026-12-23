import Mathlib.Data.Fintype.BigOperators
import Quasigroup.Incidence
import Mathlib.Tactic.Tauto

/-! Stabilized lines, coincidences after contraction and the number of
directions in bounded flats. No projective coordinates enter the counting. -/
namespace QIso.Geometry
open Finset Function

namespace Rank
variable {X : Type*} [DecidableEq X] (R : Rank X)

/-- Contracting independent data preserves all rank differences in the flat. -/
theorem survives (S T U : Finset X) (hs : S ⊆ T)
    (h : R.r (T ∪ U) = R.r T + U.card) : R.r (S ∪ U) = R.r S + U.card := by
  have h1 := R.submod (S ∪ U) T
  have h2 := R.mono (show T ∪ U ⊆ S ∪ U ∪ T from union_subset
    subset_union_right (Subset.trans subset_union_right subset_union_left))
  have h3 := R.mono (show S ⊆ (S ∪ U) ∩ T from subset_inter subset_union_left hs)
  have h4 := R.submod S U
  have h5 := R.cap U
  omega

/-- Two rank-two flats over one contraction intersect in at most one
direction if the join has larger rank. -/
theorem line_meet {A B : Finset X} {d : ℕ} (ha : R.r A = d+2)
    (hb : R.r B = d+2) (hj : d+2 < R.r (A ∪ B)) :
    R.r (A ∩ B) ≤ d+1 := by
  have := R.submod A B
  omega

/-- Veblen's incidence conclusion, conditional on the local plane
intersection property. No global Desargues or field structure is postulated. -/
theorem veblen {a b c d e : X}
    (he : R.r {e} = 1) (ha : R.r {e,a,b} = 2) (hb : R.r {e,c,d} = 2)
    (hac : R.r {a,c} = 2) (hbd : R.r {b,d} = 2)
    (meet : ∀ x y z w : X, R.r {x,y} = 2 → R.r {z,w} = 2 →
      R.r {x,y,z,w} ≤ 3 → ∃ v, R.r {v} = 1 ∧ R.r {v,x,y} = 2 ∧ R.r {v,z,w} = 2) :
    ∃ v, R.r {v} = 1 ∧ R.r {v,a,c} = 2 ∧ R.r {v,b,d} = 2 := by
  apply meet a c b d hac hbd
  have hs := R.submod {e,a,b} {e,c,d}
  have hl := R.mono (show ({e} : Finset X) ⊆ {e,a,b} ∩ {e,c,d} by simp)
  have hu := R.mono (show ({a,c,b,d} : Finset X) ⊆ {e,a,b} ∪ {e,c,d} by
    intro x hx
    simp only [mem_union, mem_insert, mem_singleton] at *
    tauto)
  omega

end Rank

variable {X Y : Type*} [DecidableEq Y] {l : ℕ}

def hits (u v : Fin l → Y) := univ.filter (fun p : Fin l × Fin l => u p.1 = v p.2)

/-- No rounding at odd line sizes. -/
theorem coincidences {u v : Fin l → Y} (hu : Injective u) (hv : Injective v)
    (hb : 2 * (univ.image u ∪ univ.image v).card ≤ 3*l) :
    l ≤ 2 * (hits u v).card := by
  have h := card_union_add_card_inter (univ.image u) (univ.image v)
  rw [card_image_of_injective _ hu, card_image_of_injective _ hv,
    card_univ, Fintype.card_fin] at h
  have he : (univ.image u ∩ univ.image v).card ≤ (hits u v).card := by
    apply card_le_card_of_surjOn (fun p => u p.1)
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := mem_image.mp h₂
    exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hj.symm⟩,rfl⟩
  omega

/-- Each completed direction has its own fresh contraction. The codomains
may be placed in a common label set, but no comparison of labels across
two different contractions is used. -/
theorem line_count (S : Finset X) (u v : X → Fin l → Y) (hl : 0 < l)
    (hu : ∀ x ∈ S, Injective (u x)) (hv : ∀ x ∈ S, Injective (v x))
    (hb : ∀ x ∈ S, 2 * (univ.image (u x) ∪ univ.image (v x)).card ≤ 3*l)
    (hone : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, u x i = v x j → u y i = v y j → x = y) :
    S.card ≤ 2*l := by
  have ht (p : Fin l × Fin l) (_ : p ∈ univ) :
      (S.filter (fun x => p ∈ hits (u x) (v x))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h'⟩ := mem_filter.mp hx
    obtain ⟨hy,h''⟩ := mem_filter.mp hy
    exact hone _ hx _ hy _ _ (mem_filter.mp h').2 (mem_filter.mp h'').2
  have hh := double_count S univ (fun x => hits (u x) (v x)) (fun _ _ => subset_univ _)
    (fun x hx => coincidences (hu x hx) (hv x hx) (hb x hx)) ht
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one] at hh
  exact Nat.le_of_mul_le_mul_left (hh.trans_eq (by ring)) hl

theorem field_order {C q N L : ℕ} (h : 1+L ≤ C^3) (hl : 2+l ≤ L)
    (hn : N ≤ 2*l) (hq : q+1 ≤ N+2) : q < 2*C^3 := by omega

theorem flat_count {j k : ℕ} (S : Finset X) (code : X → Fin j × (Fin (j-1) → Fin k))
    (hi : Set.InjOn code S) : S.card ≤ j * k^(j-1) := by
  have h := card_le_card_of_injOn code (t := univ) (fun _ _ => mem_univ _) hi
  simpa [Fintype.card_fun] using h

end QIso.Geometry
