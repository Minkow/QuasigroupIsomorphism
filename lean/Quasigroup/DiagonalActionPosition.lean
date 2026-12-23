import Quasigroup.DiagonalActionGenerators

/-! The same scan gives the same supports on both inputs. Correctness is required only for changes with all determinants one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
attribute [local instance] onPoints
variable [Fintype I]

def enumeration (a : ℕ) : Fintype (Points A a) := Fintype.ofFinite _
attribute [local instance] enumeration

def tuples (a : ℕ) := Palette.enumeration (Points A a)

theorem total (a : ℕ) : (tuples A a).length = Nat.card (Tuple A) ^ (2*(a+1)) := by
  rw [tuples,Palette.entries,← Nat.card_eq_fintype_card,Copies.volume]

variable {Z : Type z} [MulAction (Changes A) X]

def color (a : ℕ) (c : X → Z) : Points A a → X → Option Z :=
  Position.table (alphabet A) (tuples A a) c

variable [Finite X] {b : ℝ} (h : Space A (Nat.card X) a b)
include h

theorem cover (x : X) : ∃ y ∈ tuples A a, Position.Supports (alphabet A) x y := by
  obtain ⟨y,hg⟩ := support A h x
  exact ⟨y,Palette.all _ _,fun g m => hg g ((inside A g).mp m)⟩

theorem pull (c e : X → Z) (g : Changes A) (hg : determinant A g = 1) :
    test A (color A a c) g (color A a e) ↔ ∀ x, e (g • x) = c x := by
  have t := Position.table_iff (alphabet A) (tuples A a) (cover A h) c e ((inside A g).mpr hg)
  exact (forall_congr' fun _ => eq_comm).trans
    (t.trans (forall_congr' fun _ => eq_comm))

end QIso.DiagonalAction

