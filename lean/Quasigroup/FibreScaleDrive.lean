import Quasigroup.FibreScaleColor
import Quasigroup.FibreLeafService

/-! Supply every projection with the actual subgroup color procedure for its current faithful action. This step works before projection and on both sides of a proper split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open Carry Glue.Family FibreAction
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {m : ℕ} {l : List Axis.{u}} (w : Ready n c ε)
    (top : k ≤ tableZ n ε ^ 6) (big : Fintype.card α ≤ n) (room : m ≤ costLog n)
    (C : Call V 3 (fun _ => (k:ℝ)*m) O)
variable [Finite O] (p : WideBoard.Model O l n c ε) (law : KnownBoard.Laws.{u} c)
    {X : Type u}

def service :
    FibreDrive.Service C X n k (maximum n k) :=
  let s := FibreLink.uniform (V := V) (k := k) w.toReady big room (p.order w.toReady)
  FibreLeaf.semantic s (rate n c ε)
    (fun {D} B => colors w top (current w top big room D p law B))

variable (t : FibrePass.Input C X n k) (D : Frame C (maximum n k))

theorem cap :
    (service (V := V) (X := X) w top big room C p law).per =
      ⌊FibreMeter.price (profile w.toReady k) (rate n c ε)⌋₊ := rfl

theorem linked : (FibreDrive.run t (service w top big room C p law) D).links ≤
    (2+6*Nat.log2 C.activeSize) * ⌊FibreMeter.price (profile w.toReady k) (rate n c ε)⌋₊ :=
  FibreDrive.links _ _ _

end QIso.FibreScale

