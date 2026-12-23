import Quasigroup.Optimizer

/-! The compact minimum competes with every law supported on the same
letters, including laws on conditional sample spaces of a different size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Law

variable {Ω Δ Λ Γ Θ G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ]
  [Fintype Γ] [Fintype Θ] [AddCommGroup G]
  {μ : Law Ω} {ν : Law Δ} {τ : Law Λ} {ρ : Law Γ} {ζ : Law Θ}
  {X : Ω → G} {Y : Δ → G} {N : Λ → G} {A : Γ → G} {B : Θ → G} {β : ℝ}

theorem Same.neg (h : μ.Same ν X Y) : μ.Same ν (-X) (-Y) := h.map Neg.neg

theorem Same.plus (h : μ.Same ρ X A) (k : ν.Same ζ Y B) :
    (μ.prod ν).Same (ρ.prod ζ) (Law.plus X Y) (Law.plus A B) := h.map₂ k (·+·)

theorem Same.minus (h : μ.Same ρ X A) (k : ν.Same ζ Y B) :
    (μ.prod ν).Same (ρ.prod ζ) (Law.minus X Y) (Law.minus A B) := h.map₂ k (·-·)

theorem Same.dR (h : μ.Same ρ X A) (k : ν.Same ζ Y B) : μ.dR ν X Y = ρ.dR ζ A B := by
  rw [Law.dR,Law.dR,(h.minus k).ent,h.ent,k.ent]

theorem Same.dPlus (h : μ.Same ρ X A) (k : ν.Same ζ Y B) :
    μ.dPlus ν X Y = ρ.dPlus ζ A B := by
  rw [Law.dPlus,Law.dPlus,(h.plus k).ent,h.ent,k.ent]

theorem score_swap (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)
    (X : Ω → G) (Y : Δ → G) (N : Λ → G) (s t : Bool) (β : ℝ) :
    μ.score ν τ X Y N s t β = ν.score μ τ Y X N t s β := by
  rw [score,score,dPlus,dPlus,plus_comm]
  ring

theorem signed_score (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)
    (X : Ω → G) (Y : Δ → G) (N : Λ → G) (β : ℝ) :
    μ.score ν τ X (-Y) N false true β =
      μ.dR ν X Y + β * (μ.dR τ X N + ν.dR τ Y N) := by
  simp [score,plus_minus,cost,orient]

variable [Fintype G]

theorem IsBest.transfer (h : μ.IsBest ν τ X Y N β)
    (hX : ρ.Same μ A X) (hY : ζ.Same ν B Y) : ρ.IsBest ζ τ A B N β := by
  rw [IsBest,hX.dist,hY.dist]
  exact h

theorem IsBest.compare (h : μ.IsBest ν τ X Y N β)
    (ha : ∀ i, A i ∈ Set.range N) (hb : ∀ j, B j ∈ Set.range N) :
    μ.dR ν X Y + β * (μ.dR τ X N + ν.dR τ Y N) ≤
    ρ.dR ζ A B + β * (ρ.dR τ A N + ζ.dR τ B N) := by
  have e := h (a := (ρ.dist A,ζ.dist B))
    (show (ρ.dist A,ζ.dist B) ∈ face (Set.range N) ×ˢ face (Set.range N)
      from ⟨ρ.feasible ha,ζ.feasible hb⟩)
  change objective (τ.dist N) β (μ.dist X,ν.dist Y) ≤
    objective (τ.dist N) β (ρ.dist A,ζ.dist B) at e
  simpa only [objective,energy_eq] using e

theorem IsBest.compete (h : μ.IsBest ν τ X Y N β)
    (ha : ∀ i, A i ∈ Set.range N) (hb : ∀ j, -B j ∈ Set.range N) :
    μ.score ν τ X (-Y) N false true β ≤ ρ.score ζ τ A B N false true β := by
  have hh := h.compare (ρ := ρ) (ζ := ζ) (B := -B) ha hb
  rw [← signed_score, ← signed_score,neg_neg] at hh
  exact hh

theorem IsBest.first (h : μ.IsBest ν τ X Y N β) (hb : 0 ≤ β) :
    μ.dPlus ν X (-Y) + β * μ.dR τ X N ≤ (1+2*β) * τ.dR τ N N := by
  have hm := h.compare (ρ := τ) (ζ := τ) (A := N) (B := N)
    (fun i => Set.mem_range_self i) (fun i => Set.mem_range_self i)
  rw [plus_minus,neg_neg]
  linarith [mul_nonneg hb (ν.dR_nonneg τ Y N)]

end QIso.Entropy.Law
