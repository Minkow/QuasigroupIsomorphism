import Quasigroup.ConcentrateTotal
import Quasigroup.ConcentrateRank

/-! The selected subgroup always has order at least the square root of the small-set bound. Its index is large enough for the annihilator list even in the smallest case. -/
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}
open Middle
variable (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)
variable {l m : ℕ} (cond : Conditions W g d η)
  (r : Reserve W g l m) (b : Large A W g k d η)

include cond h b u in
theorem margins :
    (2:ℝ)^(η*d/2) ≤ Nat.card (pointed A k x) ∧
      2^g ≤ (pointed A k x).index := by
  obtain ⟨a,v⟩ := order A u h b.positive
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^penalty W k by positivity)
    have q := Middle.budget cond b.small
    have z : (2:ℝ)^penalty W k*2^(η*d/2) ≤ 2^(η*d) := by
      rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact z.trans (b.size.trans (by unfold Energy.num; exact_mod_cast v))
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := pointed A k x))
  rw [AddSubgroup.index_mul_card,Nat.card_eq_fintype_card (α := X)]
  exact (Nat.mul_le_mul_left _ a).trans (by rw [← mul_assoc,← pow_add]; exact b.index)

include b in
omit [Fact p.Prime] [Module (ZMod p) X] in
theorem has_point : ∃ x ∈ A, accept A k x = true := available A (live _ b.size) b.energy

def findPoint (k : ℕ) (L : List X) : Option X := L.find? fun y => decide (y ∈ A) && accept A k y

include b in
omit [Fact p.Prime] [Module (ZMod p) X] in
theorem first_ok (L : List X) (full : ∀ y, y ∈ L) :
    ∃ x ∈ A, findPoint A k L = some x ∧ accept A k x = true := by
  cases e : findPoint A k L with
  | none =>
    obtain ⟨y,v,w⟩ := has_point A b
    have t := List.find?_eq_none.mp e y (full y)
    simp [v,w] at t
  | some x =>
    have z := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at z
    exact ⟨x,z.1,rfl,z.2⟩

end QIso.Concentration

