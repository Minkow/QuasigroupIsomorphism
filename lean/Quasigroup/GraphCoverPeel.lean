import Quasigroup.PanelWindow

/-! Project the admissible maps when dropping the last coordinate. The remaining action remembers feasibility at the same old prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k a b l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)

def acts (D : J → Move s t → Prop) (e₀ : Move s t) (i : Focus s)
    (f : i.axis.V ≃+ (i.send e₀).axis.V) :=
  ∃ j ∈ H, ∃ e, D j e ∧ f = Panel.components e₀ e i

def close (D : J → Move s t → Prop) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V] (d : ℕ) (η ζ : ℝ) :=
  ∀ i, ¬ Exit (p i) d η ζ (acts H D e₀ i)

variable (D : J → Move (B::s) (C::t) → Prop)
    (b₀ : B.V ≃+ C.V) (e₀ : Move s t)

def rest (j : J) (e : Move s t) := ∃ b, D j (.cons b e)

def last (b : B.V ≃+ C.V) := ∃ j ∈ H, ∃ e, D j (.cons b e)

theorem here (b : B.V ≃+ C.V) (v : acts H D (.cons b₀ e₀) .here b) : last H D b := by
  obtain ⟨j,m,e,y,rfl⟩ := v
  cases e with
  | cons _ e => exact ⟨j,m,e,y⟩

theorem move_next (b : B.V ≃+ C.V) (e : Move s t) (i : Focus s) :
    Panel.components (.cons b₀ e₀) (.cons b e) (.next i) =
      Panel.components e₀ e i := by
  have c (w : Focus t) (z : i.send e = w) :
      (Focus.next (B := B) i).rebase (.cons b e) (.next (B := C) w)
        (congrArg (Focus.next (B := C)) z) = i.rebase e w z := by
    cases z
    rfl
  exact c _ (i.unique _ _)

theorem away (i : Focus s) (f : i.axis.V ≃+ (i.send e₀).axis.V)
    (v : acts H D (.cons b₀ e₀) (.next i) f) : acts H (rest D) e₀ i f := by
  obtain ⟨j,m,e,y,rfl⟩ := v
  cases e with
  | cons b e => exact ⟨j,m,e,⟨b,y⟩,move_next b₀ e₀ b e i⟩

end QIso.GraphCover

