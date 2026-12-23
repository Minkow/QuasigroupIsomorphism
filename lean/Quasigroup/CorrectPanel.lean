import Quasigroup.CorrectEnvelope

/-! The single-table alternative with an actual correction rule, a sparse invariant error predicate and a bound for both source and target scans. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
open Plot Palette Panel Forecast Numbering.Paper Filter
variable {s t : Shape.{u}} {Z : Type v} [DecidableEq Z] {J : Type w}
  {T W d n c : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]

structure Ready (c d : ℕ) : Prop where
  table : Panel.Room d
  window : ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) → Enough T d
  cover : Cost c d

theorem ready (c : ℕ) : ∀ᶠ d : ℕ in atTop, Ready c d := by
  filter_upwards [Panel.room,enough,cost c] with d t h y
  exact ⟨t,h,y⟩

variable [NeZero n] [Module (ZMod n) (Cell s)]

def Certified (F : Cell s → Z) (n T d : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] :=
  (∃ K : Key s Z, FitsKey F n d K ∧ K.evaluate = predict n T d F) ∧
  Fourier.density (mistake n T d F) ≤ dyadic (finalBits d)

theorem certified (en : Enough T d) (sq : Squarefree n) (base : n ≤ 2^T)
    (a : Accurate f n d) : Certified f n T d := by
  obtain ⟨K,b⟩ := a
  have h := near (show FitsKey f n d K from b)
  exact ⟨⟨K,b,(restore sq base en h).symm⟩,rare sq base en h⟩

def Tractable {X : Type u} [Fintype X] (F : X → Z) (n T d c : ℕ) [NeZero n] :=
  (comparisons n (rows T (slots d)) (slots d) F:ℝ)^c ≤ 2^((d:ℝ)^(1.02:ℝ))

variable (ρ : Ready c d) (u : Panel.Range W T d η ζ)
include ρ u

theorem panel (cap : H.card ≤ 2^prefixBits T) (len : s.length ≤ T)
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n) :
    Tractable f n T d c ∧ (∀ j, Tractable (g j) n T d c) ∧
      (Signal H f g e₀ p d η ζ ∨ Certified f n T d) := by
  have y : 1 ≤ T := le_trans (by decide : 1 ≤ 2)
    ((ρ.table.bound _ u.height).trans u.width)
  have b := cells len (fun i => (sizes i).2)
  have a := b
  rw [Fintype.card_congr e₀.act.toEquiv] at a
  refine ⟨ρ.cover T y u.ceiling _ (comparisons_le _ b base),
    fun j => ρ.cover T y u.ceiling _ (comparisons_le _ a base),?_⟩
  exact (Panel.table H f g e₀ p ρ.table u cap len sizes primes divides base sq).imp_right
    (certified f (ρ.window T u.ceiling) sq base)

end QIso.Correct

