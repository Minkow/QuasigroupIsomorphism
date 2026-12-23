import Quasigroup.SparseRotationBag

/-! Sorted events characterize a rotation including all multiplicities. No comparison depends on the order of input events. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

def display (W : Bag R Z) : Label R Z := (W.map toLex).sort (· ≤ ·)

def label (W : Bag R Z) (a : R) := display (translate a W)

omit [AddCommGroup R] in
theorem display_injective : Function.Injective (display (R := R) (Z := Z)) := by
  intro W V e
  have h := congrArg (fun l : Label R Z => (l : Multiset (R ×ₗ Z))) e
  simp only [display,Multiset.sort_eq] at h
  exact Multiset.map_injective toLex.injective h

theorem same {W V : Bag R Z} {a b : R} :
    label W a = label V b ↔ rotate (counts W) a = rotate (counts V) b := by
  rw [label,label,display_injective.eq_iff,←ext,rotate_counts,rotate_counts]

theorem length (W : Bag R Z) (a : R) : (label W a).length = W.card := by
  rw [label,display,Multiset.length_sort,Multiset.card_map,translate,Multiset.card_map]

omit [AddCommGroup R] [LinearOrder Z] in
theorem support_bound (W : Bag R Z) : (support W).card ≤ W.card :=
  (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le

theorem occupied_iff {W V : Bag R Z} {a b : R} (e : label W a = label V b) :
    a ∈ support W ↔ b ∈ support V := by
  have u := congrFun (same.mp e) 0
  rw [rotate,rotate,zero_add,zero_add] at u
  rw [positive,positive,u]

end QIso.SparseRotation

