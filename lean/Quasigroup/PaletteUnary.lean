import Quasigroup.PaletteRows

/-! One pass replaces the two class-size tests. More than K squared plus twice K colors force a set of more than K points with density strictly below one over K. -/
set_option autoImplicit false
namespace QIso.Palette
open Finset
universe u v w s t i j
variable {X : Type u} {Y : Type v} {Z : Type w} {K r W l d : ℕ}
  [Fintype X] [DecidableEq Y] (f : X → Y) (xs : List X)

theorem lift_card {D : Finset Y} (v : D ⊆ observed f) : D.card ≤ (pull f D).card := by
  have z : D ⊆ (pull f D).image f := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (v m)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,m⟩,rfl⟩
  exact (card_le_card z).trans card_image_le

theorem light_row (all : ∀ x, x ∈ xs)
    (e : (K+1)*(K+1) ≤ (labels f xs).length) :
    ∃ i : Fin (K+1), Bad K (pull f (row (labels f xs) (K+1) e i)) := by
  classical
  let S := fun i => pull f (row (labels f xs) (K+1) e i)
  have large (i : Fin (K+1)) : K+1 ≤ (S i).card :=
    (width _ e (listed f xs) i).symm.le.trans (lift_card f (realized f xs all e i))
  have pos : 0 < Fintype.card X :=
    Nat.lt_of_lt_of_le (by have u := large 0; omega : 0 < (S 0).card) (card_le_univ _)
  by_contra! fail
  have u (i : Fin (K+1)) : Fintype.card X ≤ (S i).card*K :=
    le_of_not_gt fun t => fail i ⟨large i,t⟩
  have v := sum_le_sum (s := univ) (fun i _ => u i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_mul,
    ← card_biUnion (separate f _ e (listed f xs))] at v
  have q := v.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  rw [Nat.add_mul,one_mul,mul_comm K] at q
  omega

def inspect (K : ℕ) : Option (Finset Y) :=
  if h : (K+1)*(K+1) ≤ (labels f xs).length then
    (List.ofFn (row (labels f xs) (K+1) h)).find? fun D => decide (Bad K (pull f D))
  else none

theorem found {D : Finset Y} (hit : inspect f xs K = some D) :
    Bad K (pull f D) := by
  unfold inspect at hit
  split at hit
  · have v := List.find?_some hit
    exact of_decide_eq_true v
  contradiction

theorem absent (all : ∀ x, x ∈ xs) (ok : inspect f xs K = none) :
    (observed f).card < (K+1)^2 := by
  rw [sq,← amount f xs all]
  by_contra! e
  obtain ⟨i,v⟩ := light_row f xs all e
  rw [inspect,dif_pos e] at ok
  exact List.find?_eq_none.mp ok _ (List.mem_ofFn.mpr ⟨i,rfl⟩) (decide_eq_true v)

theorem exact_test (all : ∀ x, x ∈ xs) :
    inspect f xs K = none ↔ (observed f).card < (K+1)^2 := by
  refine ⟨absent f xs all,fun h => ?_⟩
  rw [sq,← amount f xs all] at h
  exact dif_neg (not_le.mpr h)

end QIso.Palette

