import Quasigroup.AxisLetterAssign

/-! Restrict every model to the joint image of the chosen normal slices. Only the prescribed matching components are used. -/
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

variable (T : ∀ j (e : pn j = p), Three D large v j e)
    (hit : ∀ i, pn (idx i) = p)

open Subgroup
variable {Y : Type u} [Group Y] {π : Y →* ∀ i, W i} {P : ι → Subgroup Y}
    (c : Slices π P) {s : Finset ι} (mem : ∀ i, idx i ∈ s)

include mem in
theorem within (i : Fin 3) (x : Model p n) (k : ι) (h : k ∉ s) :
    lane D large idx v T hit i x k = 1 :=
  Pi.mulSingle_eq_of_ne (show k ≠ idx i by rintro rfl; exact h (mem i)) _

def model (c : Slices π P) (mem : ∀ i, idx i ∈ s) (i : Fin 3) :
    Lane (Fin n) (Fin 2) (view π P s).range p (period p) where
  F := through c (lane D large idx v T hit i) (within D large idx v T hit mem i)
  frame := coord (ZMod p) v
  x := turn (ZMod p) p
  per := turns

theorem apart : Apart (model D large idx v T hit c mem) := by
  rintro i j ne _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  apply Subtype.ext
  exact (separate D large idx v T hit i j ne x y).eq

theorem value (i : Fin 3) :
    (model D large idx v T hit c mem i).letter.val = distribute D large idx p (letter p a i) :=
  at_site D large idx v T hit i

end QIso.AxisLetter

