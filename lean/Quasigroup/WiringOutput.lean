import Quasigroup.WiringAlternative
import Quasigroup.WiringTrim

/-! For repeated shapes the returned generator limit is d squared. It depends on the original spaces only. The cost of evaluating the enlarged colors is counted separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies
variable {R : Type t} (P : R → Pattern I a) {C : R → Type w}
variable (H : Finset J) (F : Family A P C) (G : J → Family A P C)
open Numbering.Paper

open Schreier

variable [Fintype I]

def compute (n : ℕ) (U : Program A a) := trim A (result A n U)

theorem computed {U : Program A a} {g : Changes A} {L : List (Changes A)}
    (card : Nat.card (Tuple A) ≤ 2^d) (e : compute A n U = some (g,L)) :
    L.length ≤ d^2 := short A _ card e

theorem repeated (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : Fintype.card I * 2 * (a+1) ≤ T)
    (size : Bound A W d n η) (base : n ≤ 2^T) (sq : Squarefree n)
    (card : Nat.card (Tuple A) ≤ 2^d) :
    Exit A d η ζ (allowed A P H F G) ∨
      ∃ U, Routed A P H F G T d n (lengthCap η) U ∧
        Fintype.card (Cell (layout (slots A a))) ≤ 2^(d*(2*(a+1))) ∧
        (∀ j ∈ H, (reply (compute A n (U j))).Correct (agrees A P F (G j))) ∧
        ∀ j g L, compute A n (U j) = some (g,L) → L.length ≤ d^2 := by
  rcases alternative A P H F G ρ q cap len size base sq with h|⟨U,v,b⟩
  · exact Or.inl h
  refine Or.inr ⟨U,v,cells_size A a card,?_,fun _ _ _ h => computed A card h⟩
  intro j m e
  rw [compute,trim_ok]
  exact (b j m).1 e

end Copies
end QIso.Wiring

