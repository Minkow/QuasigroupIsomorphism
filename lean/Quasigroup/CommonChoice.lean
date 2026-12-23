import Quasigroup.RowPlan

/-! The point-weighted averaging step. The sample space can consist
of labelled choices and may map many-to-one to the acting group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v
variable {X : Type u} {Ω : Type v} [Fintype X] [Fintype Ω] [Nonempty Ω] {b h : ℕ}

theorem common (ok : Ω → X → Prop)
    (rate : ∀ x, Fintype.card Ω ≤ b * (univ.filter fun t => ok t x).card) :
    ∃ t, Fintype.card X ≤ b * (univ.filter (ok t)).card := by
  obtain ⟨t,_,best⟩ := exists_max_image (univ : Finset Ω) (fun t => (univ.filter (ok t)).card)
    univ_nonempty
  have rows : ∑ x : X, (univ.filter fun t => ok t x).card =
      ∑ t : Ω, (univ.filter (ok t)).card := by
    have e := sum_comm (s := (univ : Finset X)) (t := (univ : Finset Ω))
      (f := fun x t => if ok t x then (1:ℕ) else 0)
    simpa only [sum_boole,Nat.cast_id] using e
  refine ⟨t,le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := Ω))⟩
  calc
    _ = ∑ _x : X, Fintype.card Ω := by simp
    _ ≤ ∑ x : X, b * (univ.filter fun t => ok t x).card := sum_le_sum fun x _ => rate x
    _ = b * ∑ t : Ω, (univ.filter (ok t)).card := by rw [← mul_sum,rows]
    _ ≤ b * ∑ _t : Ω, (univ.filter (ok t)).card :=
      Nat.mul_le_mul_left b (sum_le_sum best)
    _ = _ := by simp only [sum_const,card_univ,smul_eq_mul]; ac_rfl

namespace Family
variable {P : Table X} (V : Family P)
def good (test : Ω → V.Names → Prop) (t : Ω) := V.active.filter (test t)

omit [Nonempty Ω] [Fintype Ω] in
theorem sufficient (test : Ω → V.Names → Prop) (t : Ω) : V.good test t ⊆ V.active :=
  filter_subset _ _

theorem choice (test : Ω → V.Names → Prop)
    (rate : ∀ i ∈ V.active, Fintype.card Ω ≤ 2^h * (univ.filter fun t => test t i).card) :
    ∃ t, Fintype.card X ≤ 2^h * (V.points (V.good test t)).card := by
  let ok (t : Ω) (x : X) := x ∈ V.row (V.good test t)
  have freq (x : X) : Fintype.card Ω ≤ 2^h * (univ.filter fun t => ok t x).card := by
    by_cases old : x ∈ V.H.S
    · have all : (univ.filter fun t => ok t x) = univ :=
        eq_univ_iff_forall.mpr fun _ => mem_filter.mpr ⟨mem_univ _,Or.inl old⟩
      rw [all,card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have active := (V.live x).mpr old
    refine (rate _ active).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (mem_filter.mpr ⟨active,(mem_filter.mp ht).2⟩)⟩
  exact common ok freq

end Family
end QIso.Glue
