import Quasigroup.PanelAlign
import Quasigroup.PanelPull

/-! Uniform output on the original table, with coverage across all prefixes. Both failure of a unary test and a large list of centers have this form. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
  (h : Costs T d η) (r : Thinning.Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (price : 1 ≤ ζ*W)
  (q : Thinning.Ratio η d a b) (up : η ≤ 1)
  (lg : d+2 ≤ 2^W) (ok : Middle.Window d)
variable (primes : ∀ i, p i ≤ 2^W)
  (large : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V)

def Signal (d : ℕ) (η ζ : ℝ) :=
  ∃ i : Focus s, Exit (p i) d η ζ (action H f g e₀ i)

include h r cap len small k w inv price q up lg ok primes large in
theorem unbalanced (u : Unresolved W d f) : Signal H f g e₀ p d η ζ := by
  obtain ⟨i,v⟩ := pullback H f g e₀ h.toConfig r cap len small k w inv price q up lg ok u
  refine ⟨i,?_⟩
  exact @v (p i) inferInstance (inferInstanceAs (Module (ZMod (p i)) i.axis.V))
    (inferInstanceAs (Module (ZMod (p i)) (i.send e₀).axis.V)) (primes i) (large i)

theorem overloaded (y : VectorExit (product s) p f (target e₀) H g d η) :
    Signal H f g e₀ p d η ζ := by
  obtain ⟨i,c,x,L,v,a,b,n,j,t⟩ := y
  refine ⟨i,Or.inl (Or.inr ⟨c,x,L,v,a,b,n,j,?_⟩)⟩
  rintro _ ⟨_,⟨e,⟨u,h₁,h₂⟩,rfl⟩,rfl⟩
  exact t u h₁ e.act (components e₀ e) (aligns e₀ e) h₂

end QIso.Panel

