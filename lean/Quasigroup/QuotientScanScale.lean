import Quasigroup.QuotientScanLocal
import Quasigroup.RootScanEntry

/-! One component of the joint matrix input with the exact order used in the previous computation. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts RowScan
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable (D : Input G) (A : Deck D.V) (S : List G) (gen : groupOf S = ⊤)
    (vol : D.p^D.d ≤ 2^(L*d))
include r law gen vol

def record (d z : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (vol : D.p^D.d ≤ 2^(L*d)) : Output D.X D.p (rankCut d z) :=
  let h := room_for r D A vol
  output A (S.map D.view) (flagOf D A S gen) (RootScan.planner D.p) (rankCut d z)
    (maps_all D S gen) D.faithful (law D.p) h.1 h.2

theorem record_list : (record D A S gen d z r law vol).list =
    RowScan.run RootScan.planner D A S gen d z r law vol :=
  output_list A _ (maps_all D S gen) (flagOf D A S gen) (RootScan.planner D.p)
    D.faithful (law D.p) (room_for r D A vol).1 (room_for r D A vol).2

theorem record_exact :
    ∃ M : D.Answer (rankCut d z), Valid D.p D.d (rankCut d z)
      (record D A S gen d z r law vol) M := by
  have h := room_for r D A vol
  have t := output_exact A _ (maps_all D S gen) (flagOf D A S gen) (RootScan.planner D.p)
    D.faithful (law D.p) h.1 h.2 ((by decide : 19 ≤ 43).trans r.first.high)
  change ∃ M : WideCut D.X D.p A.vectors.length (rankCut d z), Valid D.p A.vectors.length
      (rankCut d z) (record D A S gen d z r law vol) M at t
  rw [A.length D.p] at t
  exact t

end QIso.QuotientScan

