import Quasigroup.VectorModelBounds
import Quasigroup.ReturnCapQuery

/-! A translation offset on a row is determined by the image of a single original base point under the inverse translation. This caps the correction by the number of positions. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

open PhaseScan

theorem back_value (c : Certified n B S) (g : groupOf S) (a : Index n B S) :
    (device c).offset g.val a = -values a.val.1 S a.val.2 (g.val⁻¹ • a.val.1) := by
  have m : g.val • a.val.1 ∈ orbit S a.val.1 := ⟨g,rfl⟩
  have eq : base B S (g.val • a.val.1) = a.val.1 :=
    (same m).trans (key_mem.mp a.property).1
  change -values a.val.1 S a.val.2 (g.val⁻¹ • base B S (g.val • a.val.1)) = _
  rw [eq]

theorem key (c : Certified n B S) :
    ReturnCap.Reads X (fun g : groupOf S => (device c).offset g.val) := by
  intro a
  refine ⟨fun g => g.val⁻¹ • a.val.1,fun g h e => ?_⟩
  dsimp only at e ⊢
  rw [back_value,back_value,e]

end QIso.VectorModel

