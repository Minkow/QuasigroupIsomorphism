import Quasigroup.AxisReturnInput

/-! Choose the actual lifted seed and compile the marked solver on it. Only the locations of one-row dual probes enter the position count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 462000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

open AxisScale FibreResidual

def prepared :=
  AxisScale.seed p.w p.top p.p (map f S M) (controlled p size room f S M) p.law
    (front A f S M) (faithful A f S M) (keys s) (generates s)

def tariff :=
  AxisScale.limit n (KnownBoard.subgroup (prepared p size room A f S M s).joint.cover p.law).index ε

def charged :
    let u := (prepared p size room A f S M s).joint
    AxisScale.Paid ((perm (M.laws f) S (depth n ε)).comp u.cover.point) a (costLog n)
      (tableZ n ε^8*costLog n^2) (losses (tableZ n ε))
      (tariff p size room A f S M s) (unitCost n ε) :=
  AxisScale.board p.w p.top p.p (map f S M) (controlled p size room f S M) p.law
    (front A f S M) (faithful A f S M) (keys s) (generates s) (points p A f S M)
    (perm (M.laws f) S (depth n ε)) (FibreResidual.positions p size t f)
    ((FibreSlot.field t f ne).trans (single_slot p.w p.top))

end QIso.AxisReturn

