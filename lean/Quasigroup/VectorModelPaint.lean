import Quasigroup.VectorModelCache
import Quasigroup.VectorModelCertificate

/-! Compute all sparse tags and shifts once for an input coloring. Subsequent graph labels and affine equations use the same cached table. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

def paint (n : ℕ) [NeZero n] (B : Deck X) (S : List G) (f : X → Z) :=
  let O := PhaseScan.positions n B S
  let q := fun a : PhaseScan.Index n B S => SparseRotation.report S a.val f
  let T := store O q
  let H := fetch O q T
  Shifts.Pattern.mk (fun a => (H a).1) (fun a => (H a).2)

theorem paint_eq (f : X → Z) : paint n B S f = SparseRotation.paint n B S f := by
  unfold paint
  dsimp only
  rw [fetch_eq]
  rfl

theorem reads {A : Type w} [AddCommGroup A] [AddAction A X] [Finite A] [Module (ZMod n) A]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S)) (c : Certified n B S)
    (f h : X → Z) (g : G) :
    (device c).Exact (paint n B S f) (paint n B S h) g ↔ ∀ x, f x = h (g • x) := by
  rw [paint_eq,paint_eq]
  exact recognizes r c f h g

end QIso.VectorModel

