import Quasigroup.SmallIndexSL
import Quasigroup.SupportNumerics

/-! Uniform small-index theorem, expressed with the logarithm in
base the order of the matrix field. Both constants are absolute. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

variable [Finite K] {b : ℝ}

theorem linear_support (P : Subgroup (SpecialLinearGroup N K))
    (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) P.index ≤ b*Fintype.card N) :
    ∃ B : Block P, (B.s : ℝ) ≤ 168*b := by
  letI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  obtain ⟨room,bound,loss⟩ := support_numbers Finite.one_lt_card
    (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := P))) nonneg large idx
  obtain ⟨B,h⟩ := small_index (ringChar K) P _ room bound
  exact ⟨B,(Nat.cast_le.mpr h).trans loss⟩

theorem short_support (P : Subgroup (SpecialLinearGroup N K))
    (nonneg : 0 ≤ b) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) P.index ≤ b*Fintype.card N) :
    ∃ s : ℕ, (s : ℝ) ≤ 168*b ∧ ∃ v : Fin s → N → K, ∃ f : Fin s → ((N → K) →ₗ[K] K),
      ∀ g : SpecialLinearGroup N K, (∀ j, g.val *ᵥ v j = v j) →
        (∀ j x, f j (g.val *ᵥ x) = f j x) → g ∈ P := by
  obtain ⟨B,h⟩ := linear_support P nonneg large idx
  exact ⟨B.s,h,B.vectors,B.forms,fun _ => B.stabilizer⟩

theorem no_small_index (P : Subgroup (SpecialLinearGroup N K))
    (nonneg : 0 ≤ b) (tiny : 7*b < 1) (large : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) P.index ≤ b*Fintype.card N) : P = ⊤ := by
  letI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  obtain ⟨room,bound,_⟩ := support_numbers Finite.one_lt_card
    (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := P))) nonneg large idx
  obtain ⟨B,h⟩ := small_index (ringChar K) P _ room bound
  have z : B.s = 0 := by rw [Nat.floor_eq_zero.mpr tiny] at h; omega
  have bad (j : Fin B.s) : False := by have := j.isLt; omega
  exact top_unique (fun g _ => B.stabilizer (fun j => (bad j).elim) (fun j => (bad j).elim))

end QIso.SmallIndex
