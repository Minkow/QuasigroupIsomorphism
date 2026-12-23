import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card

/-! A single pass of membership tests suffices to shorten any
generating list. The supplied membership algorithm can depend on
the group representation. -/
set_option autoImplicit false
namespace QIso.Short
universe u
variable {G : Type u} [Group G]

def groupOf (s : List G) := Subgroup.closure {g | g ∈ s}

def select (member : G → List G → Bool) : List G → List G
  | [] => []
  | g::s =>
    let t := select member s
    if member g t then t else g::t

omit [Group G] in
theorem contained (member : G → List G → Bool) (s : List G) :
    (select member s).Sublist s := by
  induction s with
  | nil => exact .slnil
  | cons g s ih =>
    rw [select]
    split
    · exact ih.cons g
    exact ih.cons₂ g

theorem extend (g : G) (s : List G) :
    groupOf (g::s) = Subgroup.closure {g} ⊔ groupOf s := by
  unfold groupOf
  rw [← Subgroup.closure_union]
  congr 1
  ext
  simp

variable {member : G → List G → Bool}
    (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)

include ok in
theorem generates (s : List G) : groupOf (select member s) = groupOf s := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    rw [select,extend]
    split
    · rename_i h
      have mem := (ok g _).mp h
      rw [ih] at mem
      rw [ih,sup_eq_right.mpr ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr mem))]
    rw [extend,ih]

theorem doubles [Finite G] {H K : Subgroup G} (h : H < K) :
    2*Nat.card H ≤ Nat.card K := by
  have strict := lt_of_not_ge fun c => h.ne (Subgroup.eq_of_le_of_card_ge h.le c)
  obtain ⟨m,hm⟩ := Subgroup.card_dvd_of_le h.le
  rw [hm] at strict ⊢
  have b : 2 ≤ m := by
    by_contra t
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> simp at strict
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ b

include ok in
theorem short [Finite G] (s : List G) :
    2^(select member s).length ≤ Nat.card (groupOf (select member s)) := by
  induction s with
  | nil => exact Nat.card_pos
  | cons g s ih =>
    rw [select]
    split
    · exact ih
    rename_i h
    have fresh : g ∉ groupOf (select member s) := mt (ok g _).mpr h
    have lt : groupOf (select member s) < groupOf (g :: select member s) := by
      refine lt_of_le_not_ge (by rw [extend]; exact le_sup_right) ?_
      intro le
      exact fresh (le (Subgroup.subset_closure (by exact List.mem_cons_self)))
    rw [List.length_cons,pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (doubles lt)

end QIso.Short
