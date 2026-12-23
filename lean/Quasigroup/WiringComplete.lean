import Quasigroup.WiringAnswer

/-! Either an exit in one of the original named variables or a bounded set of suites produced by the same formula and reader for every target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
variable [Fintype I] (H : Finset J) (F : Tuple A → Z) (g : J → Tuple A → Z)
open Numbering.Paper Flatten
open scoped Forecast Panel

def Planned (T d n r : ℕ) (U : J → SuiteAt A) :=
  ∃ (p : Focus (layout A) → ℕ) (_ : ∀ i, Fact (Nat.Prime (p i)))
    (_ : ∀ i, Module (ZMod (p i)) i.axis.V)
    (_ : ∀ i, Module (ZMod (p i)) (i.send (1 : Move (layout A) (layout A))).axis.V)
    (B : Formula Z (layout A))
    (R : Catalog.Reader Z (layout A) (layout A) (Formula Z (layout A))),
    B.Valid (table A F) ∧ B.cost ≤ 2^Restriction.footprint d ∧ R.pool.asks.card ≤ B.cost ∧
    (∑ j ∈ H, (Catalog.attempts 1 p R r d (table A (g j))).count) ≤ 2^prefixBits T ∧
    U = suites (table A ∘ g) 1 p R B r d ∧ Solved A H F g T d n U

theorem complete (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : Fintype.card I ≤ T)
    (size : Bound A W d n η) (base : n ≤ 2^T) (sq : Squarefree n) :
    ExitAt A d η ζ (genuine A H F g) ∨ ∃ U, Planned A H F g T d n (lengthCap η) U := by
  by_cases quiet : ExitAt A d η ζ (genuine A H F g)
  · exact Or.inl quiet
  obtain ⟨p,v,c,e,k,b,z,y⟩ := prepare A H F g size quiet
  have u := (Move.complete H (table A ∘ g) (1 : Move (layout A) (layout A)) p
    ρ q cap ((width A).trans_le len) z k b base sq (table A F)).resolve_left y
  obtain ⟨B,R,a,_,_,l,i,_,_,j,w⟩ := u
  exact Or.inr ⟨_,p,v,c,e,B,R,a,l,i,j,rfl,w⟩

end QIso.Wiring

