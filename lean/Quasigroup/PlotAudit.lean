import Quasigroup.PlotCover

/-! Retain the exact hypotheses tested at every prefix. In arity one only the size dichotomy and the zero center are needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
namespace Plan
variable (p : Plan s) (M : Finset (Cell s →+ B.V)) (P : Cell (B::s) → Prop)
variable (τ L γ : ℝ)

inductive Ready (τ L γ : ℝ) : {s : Shape.{u}} → Plan s → (Cell s → Prop) → Prop where
  | nil {Q} : Ready τ L γ empty Q
  | unary {B : Block.{u}} {P : Cell [B] → Prop} {M : Finset (Cell [] →+ B.V)}
      (zero : (0 : Cell [] →+ B.V) ∈ M) (d : Sparse.Dichotomy (fibers P) L) :
      Ready τ L γ (step M empty) P
  | more {s : Shape.{u}} {B : Block.{u}} {P : Cell (B::s) → Prop}
      {M : Finset (Cell s →+ B.V)} {p : Plan s}
      {K : Type} [Field K] [Fintype K] [Module K B.V]
      {S : Scale (Cell s × B.V)} {r : ℕ}
      (d : Sparse.Dichotomy (fibers P) L)
      (t : Sparse.Conditions (K := K) (I := Fin r) S
        (Sparse.trimmed (fibers P) L) M τ γ)
      (earlier : Ready τ L γ p (residual P M)) :
      Ready τ L γ (step M p) P

def suspects := Sparse.values (Sparse.trimmed (fibers P) L) M τ

inductive Alert (τ L : ℝ) : {s : Shape.{u}} → Plan s → (Cell s → Prop) → Prop where
  | single {B : Block.{u}} {P : Cell [B] → Prop} {M : Finset (Cell [] →+ B.V)}
      (small : num (fibers P 0) ≤ L)
      (point : ∃ b ∈ fibers P 0, b ≠ 0) :
      Alert τ L (step M empty) P
  | current {s : Shape.{u}} {B : Block.{u}} {P : Cell (B::s) → Prop}
      {M : Finset (Cell s →+ B.V)} {p : Plan s}
      (short : num (suspects M P τ L) ≤ num M*(L/τ))
      (point : ∃ b ∈ suspects M P τ L, b ≠ 0) :
      Alert τ L (step M p) P
  | earlier {s : Shape.{u}} {B : Block.{u}} {P : Cell (B::s) → Prop}
      {M : Finset (Cell s →+ B.V)} {p : Plan s}
      (a : Alert τ L p (residual P M)) :
      Alert τ L (step M p) P

theorem no_hit (x : Cell s) (v : residual P M x) (z : (0 : Cell s →+ B.V) ∈ M) :
    ∃ b ∈ fibers P x, b ≠ 0 := by
  obtain ⟨b,t,m⟩ := v
  exact ⟨b,t,(m _ z).symm⟩

end Plan

end QIso.Plot

