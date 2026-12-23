import Quasigroup.FlagRunPrimes

/-! Uniform full-table theorem for the number of flag-search nodes. All input spaces, primes, pattern families, and colors are quantified after the eventual size threshold. A plan always admits its reference corrections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Filter Carry Wiring Wiring.Copies Shifts Short Schreier
universe u v w z
variable {d n s m : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

theorem full_tables :
    ∀ᶠ d : ℕ in atTop, ∀ {I : Type v} [Fintype I] (A : I → Axis.{u}),
      Nat.card (Tuple A) ≤ 2^d → (Fintype.card I:ℝ) ≤ (d:ℝ)^σ →
      Real.logb 2 (modulus A) ≤ (d:ℝ)^σ →
      ∀ {a : ℕ}, a+1 ≤ size d → ∀ {R : Type w} (K : R → Pattern I a)
      {C : R → Type z} (F G : Family A K C),
      ∃ P : SearchPlan K F G d (modulus A), ∀ D : P.Data,
        Result A d (agrees A K F G) (agrees A K F F)
          (P.tree D (start A)) (P.answer D (start A)) := by
  filter_upwards [room] with d h
  intro I _ A total b n a ar R K C F G
  exact tables K F G h (squarefree A) (divisor A) (modulus_bound A n)
    (Nat.cast_le.mp (b.trans (Nat.le_ceil _))) total ar

theorem position_action :
    ∀ᶠ d : ℕ in atTop, ∀ {I : Type v} [Fintype I] (A : I → Axis.{u}),
      Nat.card (Tuple A) ≤ 2^d → (Fintype.card I:ℝ) ≤ (d:ℝ)^σ →
      Real.logb 2 (modulus A) ≤ (d:ℝ)^σ →
      ∀ {X : Type (max u v)} [MulAction (Changes A) X] [Fintype X],
        Nat.card X ≤ 2^(d*(2*size d)) → ∀ {Z : Type z} (c e : X → Z),
        ∃ P : Plan A c e (configure d (modulus A) (size d)), ∀ D : P.Data,
          Result A d (ScalarOrbit.Matches c e) (ScalarOrbit.Matches c c)
            (P.tree D (start A)) (P.answer D (start A)) := by
  filter_upwards [room] with d h
  intro I _ A total b n X _ _ cards Z c e
  have r := h.ready (squarefree A) (divisor A) (modulus_bound A n)
    (Nat.cast_le.mp (b.trans (Nat.le_ceil _))) total cards
  exact ⟨plan r c e,specification h r _⟩

end QIso.FlagRun

