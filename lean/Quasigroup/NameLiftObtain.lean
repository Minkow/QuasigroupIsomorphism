import Quasigroup.NameLiftReturn
import Quasigroup.NameLiftLiteral

/-! Solve the name-family comparison over a whole input coset. The same interface also handles an ordinary color board. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000
variable {b : Range G}
variable [Finite G] {l : List Axis.{u}} (a : NameBoard.Model G l n)
    (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)

namespace Range.Way
variable (F : b.Way X Y) [Fintype X] [DecidableEq X] (cap : Nat.card X ≤ NameBoard.limit n ε)

open scoped Pointwise

def align [Fintype I] [Fintype J] (A : Rows I X) (B : Rows J Y)
    (left : Nat.card I ≤ 2^(2*costLog n)) (right : Nat.card J ≤ 2^(2*costLog n)) :
    Response (F.aligns A B) n c ε := by
  letI := F.action
  let t := NameBoard.transport (a.restrict (groupOf b.S)) w law cap A.list
    (B.back F.root).list 1 (Short.internal b.S)
    (A.length.trans_le left) ((Rows.length _).trans_le right)
  apply b.restore t (fun _ p => p.choose)
  intro h
  exact (and_iff_right (b.any h)).trans ((F.aligns_iff A B h).trans (F.key h).symm)

def paint {T : Type v} [DecidableEq T] (f : X → T) (d : Y → T) :
    Response (F.Good (fun e => ∀ x, f x = d (e x))) n c ε := by
  letI := F.action
  let t := NameBoard.filter (a.restrict (groupOf b.S)) w law cap 1 (Short.internal b.S)
    f (fun x => d (F.root x))
  apply b.restore t (fun _ p => p.choose)
  intro h
  refine (and_iff_right (b.any h)).trans (Iff.trans ?_ (F.key h).symm)
  exact forall_congr' fun x => by rw [F.apply]

end Range.Way

end QIso.NameLift

