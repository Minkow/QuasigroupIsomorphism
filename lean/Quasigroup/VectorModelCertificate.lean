import Quasigroup.VectorModelTransfer
import Quasigroup.SparseRotationCheck

/-! A certificate in Prop packages the group laws, column image and the equality of the stored matrix with the actual offset columns. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

open PhaseScan

structure Certified (n : ℕ) [NeZero n] (B : Deck X) (S : List G) : Prop where
  law : Law n B S
  image : Witness S (offset (n := n) (B := B) (S := S)) law.perm
  columns : ∀ k : Fin S.length, column (n := n) (B := B) k = offset (S.get k)

def device (c : Certified n B S) := VectorModel.action c.image

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r

theorem certified : Certified n B S where
  law := PhaseScan.law r
  image := witness (PhaseScan.layer r (n := n) (B := B))
  columns := read_column r

theorem recognizes [Finite A] [Module (ZMod n) A] (c : Certified n B S)
    (f h : X → Z) (g : G) :
    (device c).Exact (SparseRotation.paint n B S f) (SparseRotation.paint n B S h) g ↔
      ∀ x, f x = h (g • x) := SparseRotation.equivalent r f h g

end QIso.VectorModel

