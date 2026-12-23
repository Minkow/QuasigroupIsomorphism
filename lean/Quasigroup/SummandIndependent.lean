import Quasigroup.SummandGraph
import Quasigroup.ReturnCounts
import Mathlib.Algebra.Field.ZMod

/-! If the first-summand energy is small, a full grid with all its values independent exists for every choice of representatives. Rows and columns may be repeated in the quantifier. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Summands
open Finset Energy Fourier
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A B : Finset X) (f : X → X) (P : X → Prop)
  (v : ∀ x, P x → f x ∈ A ∧ x-f x ∈ B)

variable {p r : ℕ} [Fact p.Prime] [Module (ZMod p) X]

include v in
theorem dependent (h : Dependent f P (ZMod p) (Fin r)) :
    (density P/p)^(4*r^2)*(Fintype.card X:ℝ)^3 ≤ power A*num B^3 := by
  obtain ⟨a,e⟩ := Energy.choose f P h
  have j := (pow_le_pow_left₀
    (pow_nonneg (div_nonneg (Energy.mass P) (Nat.cast_nonneg _)) _) e 4).trans (prob f P a)
  rw [Fintype.card_fin,ZMod.card,← pow_mul,mul_comm (r^2) 4] at j
  exact (mul_le_mul_of_nonneg_right j (by positivity)).trans (density_le A B f P v)

def target (p r : ℕ) (X : Type u) [Fintype X] :=
  ((1:ℝ)/2/p)^(4*r^2)*(Fintype.card X:ℝ)^3

include v in
theorem independent (big : 1/2 ≤ density P)
    (small : power A*num B^3 < target p r X) :
    ∃ w : Board (Fin r) X, full P w ∧
      LinearIndependent (ZMod p) (fun i : Fin r × Fin r => f (atCell w i)) := by
  by_contra! none
  have h : target p r X ≤ _ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right big
      (Nat.cast_nonneg (α := ℝ) p)) (4*r^2))
      (by positivity : 0 ≤ (Fintype.card X:ℝ)^3)).trans (dependent A B f P v none)
  exact small.not_ge h

omit [Fact p.Prime] [Module (ZMod p) X] in
theorem dense (S : Finset X) (y : Fintype.card X ≤ 2*S.card) :
    1/2 ≤ density (fun x => x ∈ S) := by
  change 1/2 ≤ (∑ x, Returns.ind S x)/(Fintype.card X:ℝ)
  rw [Returns.sum_ind,num,le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))]
  have h : (Fintype.card X:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast y
  linarith

end QIso.Summands

