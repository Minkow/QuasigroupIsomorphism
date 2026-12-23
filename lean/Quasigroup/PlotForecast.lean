import Quasigroup.PlotOutcome

/-! A table on an actual shape, with explicit digit encoding, projected sparse relations and a missing-pattern estimate. The successful output consists of a cyclic key of the stated width and a near prediction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
open Fourier.Predictor Fourier.Score
variable {C : Type w} [Fintype C]
  (n : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] (M : AddSubgroup (Form (Cell s)))
  (b : ℕ) (l : List (Cell s)) (all : ∀ x, x ∈ l) (L : List Z)
  (e : Z ↪ (C → Bool)) (f : Cell s → Z) {δ : ℝ}
open Sparse
universe i j y a z
variable {J : Type j} [Fintype J] {Y : J → Type y}
  [∀ h, AddCommGroup (Y h)] [∀ h, Fintype (Y h)]
  (U : ∀ h, Finset (Cell s →+ Y h)) (τ : ℝ) (P : ∀ h, Dual (Cell s) →+ Y h)
  {K : J → Type a} [∀ h, Field (K h)] [∀ h, Fintype (K h)] [∀ h, Module (K h) (Y h)]
  {I : Type i} [Fintype I] [DecidableEq I]
  (S : ∀ h, Scale (Cell s × Y h)) {γ : ℝ}
  {T : Type z} [Fintype T] [DecidableEq T] [Nonempty T]
  (complete : ∀ x, x ∈ L) {r ε : ℝ}

include complete in
theorem forecast (bp : 0 < b) (h : Separates (fun i => P i)) (p : IndependentBlocks U M P)
    (d : Routed (K := K) (I := I) (directions n (indicators e f) b) (fun i => P i) U τ S
      (γ := γ))
    (a : Estimate M (Fintype.card J*γ) r (1/(b:ℝ)) ε)
    (few : Few T f) (nd : 0 ≤ δ) (slack : (Fintype.card T:ℝ)^3 * ε ≤ δ^(Fintype.card T^3)) :
    PointExit (directions n (indicators e f) b) (fun i => P i) U τ (width n b C) ∨
    obstruction n M b l all e f ∨ Approx (slots M) n f (Fintype.card C*δ) := by
  rcases predict U τ M P S e f l all L complete bp h p d a few nd slack with z|v
  · exact Or.inl z
  exact Or.inr (outcome _ _ _ _ _ _ _ _ v)

end QIso.Plot

