import Quasigroup.SamplerResult

/-! Use the full point list when it is already short enough. This avoids building the family of cells on small instances. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {xs : List X} {F : Finset (Finset X)} {A : Finset X} {b : ℕ}

def plan (b : ℕ) (xs : List X) :=
  if xs.length ≤ lengthCap (Fintype.card X) b then xs else probes b xs

theorem cap (b : ℕ) (xs : List X) :
    (plan b xs).length ≤ lengthCap (Fintype.card X) b := by
  unfold plan
  split
  · assumption
  exact short _ _

theorem dense_list (full : ∀ x, x ∈ xs) (dense : Fintype.card X ≤ b*A.card) :
    ∃ l : List X, l ≠ [] ∧ Wide b l ∧ ∀ x ∈ l, x ∈ A ∧ x ∈ shift 0 xs := by
  let l := xs.filter fun x => decide (x ∈ A)
  have m (x : X) : x ∈ l ↔ x ∈ A := by
    simp only [l,List.mem_filter,full,true_and,decide_eq_true_eq]
  refine ⟨l,?_,?_,?_⟩
  · have h : 0 < A.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le dense)
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact List.ne_nil_of_mem ((m x).mpr hx)
  · intro H a h
    let j : A → H := fun x => ⟨x.val-a,h x.val ((m _).mpr x.property)⟩
    have inc : Function.Injective j := fun x y e =>
      Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e))
    have u : A.card ≤ Nat.card H := by
      simpa only [Nat.card_eq_fintype_card (α := ↥A),Fintype.card_coe] using
        Nat.card_le_card_of_injective j inc
    have v := dense.trans (Nat.mul_le_mul_left _ u)
    have w : 0 < Fintype.card X := Fintype.card_pos
    rw [mul_assoc]
    omega
  exact fun x hx => ⟨(m x).mp hx,List.mem_map.mpr ⟨x,full x,add_zero x⟩⟩

theorem capture (hb : 0 < b) (full : ∀ x, x ∈ xs) (dense : Fintype.card X ≤ b*A.card) :
    ∃ (a : X) (l : List X), l ≠ [] ∧ Wide b l ∧
      (∀ x ∈ l, x ∈ A ∧ x ∈ shift a (plan b xs)) := by
  unfold plan
  split
  · exact ⟨0,dense_list full dense⟩
  exact supports hb full dense

end QIso.Sampler

