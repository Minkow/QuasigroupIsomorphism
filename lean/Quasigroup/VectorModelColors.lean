import Quasigroup.VectorModelPalette
import Quasigroup.ParallelCost

/-! Numbering the row labels and the two bit colors preserves the coarse comparison in both directions. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {A : Type t} [AddCommGroup A] {Z : Type*} [DecidableEq Z]
    {K : Type l} {D : K → Type r} [∀ k, AddCommGroup (D k)] [∀ k, DecidableEq (D k)]
    (O : Deck I) (P : Action G I A R) (φ : ∀ k, R →+ D k) (a b : Pattern I R Z)

def colors : (P.Points φ → ℕ) × (P.Points φ → ℕ) :=
  let L := palette O a b
  ((number L) ∘ P.bits φ a,(number L) ∘ P.bits φ b)

omit [DecidableEq Z] in
theorem known (x : P.Points φ) :
    Known (palette O a b) (P.bits φ a x) ∧ Known (palette O a b) (P.bits φ b x) := by
  rcases x with i|⟨k,w⟩
  · exact available O a b i
  · exact ⟨trivial,trivial⟩

theorem size (x : P.Points φ) :
    (colors O P φ a b).1 x < 2*Nat.card I + 2 ∧ (colors O P φ a b).2 x < 2*Nat.card I + 2 := by
  rw [←short O a b]
  exact ⟨below (known O P φ a b x).1,below (known O P φ a b x).2⟩

theorem color_eq (x y : P.Points φ) :
    (colors O P φ a b).1 x = (colors O P φ a b).2 y ↔ P.paint φ a x = P.paint φ b y :=
  (agree (known O P φ a b x).1 (known O P φ a b y).2).trans (P.paint_bits φ a b x y)

theorem coarse (g : G) :
    (∀ x : P.Points φ, (colors O P φ a b).1 x = (colors O P φ a b).2 (g • x)) ↔
      P.Coarse φ a b g :=
  (forall_congr' fun x => color_eq O P φ a b x (g • x)).trans (P.paint_iff φ a b g)

end QIso.VectorModel

