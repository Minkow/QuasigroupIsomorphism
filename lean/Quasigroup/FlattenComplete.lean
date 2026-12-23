import Quasigroup.FlattenSuites

/-! A slot exit or a bounded disjunction of simultaneous linear and quadratic constraints on the original pair of products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}
open Catalog Palette Numbering.Paper Restriction Forecast
open scoped Forecast Panel
variable {J : Type i} {d T W : ℕ} {η ζ : ℝ}
    {F : Cell s → Z} (H : Finset J) (g : J → Cell t → Z)
    (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : s.length ≤ T)
    (size : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)
include ρ q cap len size primes divides base sq

theorem complete (F : Cell s → Z) :
    Panel.Signal H F g e₀ p d η ζ ∨
      ∃ L : J → Suite s t, Valid H g F T d L ∧
        (∑ j ∈ H, (L j).flatten.length) ≤ 2^(prefixBits T+footprint d) := by
  rcases Catalog.complete H g e₀ p ρ q cap len size primes divides base sq F with u|v
  · exact Or.inl u
  obtain ⟨A,R,_,w⟩ := convert H g e₀ p v
  exact Or.inr ⟨_,w,total H g w⟩

end QIso.Flatten

