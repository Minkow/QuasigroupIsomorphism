import Quasigroup.AxisLetterPadding
import Quasigroup.SliceLiftSame

/-! Construct the three large prime-field blocks in every matching component before assigning any of the moving letter indices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000


open Matrix AxisFrame AxisPlace
variable {n : ℕ} (v : Fin 2 ↪ Fin n) (many : ∀ j, 3*n ≤ 4*(D j).m)
abbrev Model (p n : ℕ) [Fact p.Prime] := SpecialLinearGroup (Fin n) (ZMod p)

structure Three (j : ι) (e : pn j = p) where
  F : Fin 3 → Model p n →* W j
  commute : ∀ i k, i ≠ k → ∀ x y, Commute (F i x) (F k y)
  exact_letter : ∀ i, F i ((coord (ZMod p) v).push (turn (ZMod p) p)) =
    slot D large j e (letter p a i)

include many
theorem plant (j : ι) (e : pn j = p) : Nonempty (Three D large v j e) := by
  letI : CharP (D j).K p := e ▸ (D j).char
  obtain ⟨F,t,k⟩ := panel (D j).K (l := p) (first a) v (by
    rw [Fintype.card_fin]; exact many j) (fit (D j) large)
  exact ⟨⟨fun i => (D j).f.comp (F i),fun i u h x y => (t i u h x y).map (D j).f,
    fun i => congrArg (D j).f (k i)⟩⟩

end QIso.AxisLetter

