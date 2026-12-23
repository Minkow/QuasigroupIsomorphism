import Quasigroup.FrameMoveSolved

/-! An exit in an original slot or a single shared reader followed by exact coset answers on all targets. This is an algebraic reduction and an interface count, without a bit-cost assertion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Catalog Palette Numbering.Paper Restriction Forecast
open scoped Forecast Panel
variable {n : ℕ}
variable {J : Type w} {d T W : ℕ} {η ζ : ℝ}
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

def Batch (F : Cell s → Z) (T d n r : ℕ) :=
  ∃ (A : Formula Z s) (R : Reader Z s t (Formula Z t)),
    A.Valid F ∧ A.evaluate = F ∧ A.nodes ≤ 2^(17*T^6) ∧ A.cost ≤ 2^footprint d ∧
    R.pool.asks.card ≤ A.cost ∧
    Sound (Shared.rel (H.image g) F) Catalog.answer (Shared.allowance T s.length) R A.push ∧
    Covers e₀ p R A (H.image g) F r d T ∧
    (∑ j ∈ H, (attempts e₀ p R r d (g j)).count) ≤ 2^prefixBits T ∧
    Solved e₀ H g F T d n (suites g e₀ p R A r d)

include len size divides base sq in
theorem close {r : ℕ} (h : Compiled e₀ p H g F T n d r) : Batch H g e₀ p F T d n r := by
  obtain ⟨A,R,a,_,e,l,b,c,f,v,w⟩ := h
  exact ⟨A,R,a,e,l,b,c,f,v,w,verified e₀ sq (Panel.kills p divides) base len
    (fun i => (size i).2) (provided H g e₀ p b v w)⟩

include ρ q cap len size primes divides base sq in
theorem complete (F : Cell s → Z) :
    Panel.Signal H F g e₀ p d η ζ ∨ Batch H g e₀ p F T d n (lengthCap η) :=
  (Catalog.complete H g e₀ p ρ q cap len size primes divides base sq F).imp_right
    (close H g e₀ p len size divides base sq)

end QIso.Plot.Move

