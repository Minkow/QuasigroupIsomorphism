import Quasigroup.BatchAllCap
import Quasigroup.BatchBookBound

/-! One record represents one end and one name. Recover the precise base coset of all allowed single-row comparisons, charging the actual root trials. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (d : Display U) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (left : Cap V M k) (right : Cap V N k)

include left right in
theorem both (b : ULift.{u} Bool) : Cap V (side M N b) k := by
  unfold side
  split
  · exact right
  exact left

def ask (r : G) (S : List G) (x y : Key V) : Shot G n (BatchFee.step c) ε := by
  let J := BatchRoot.tries U (side M N x.1) (side M N y.1) x.2 y.2 a m d r S
  refine ⟨Records.join (J.map Attempt.state),
    BatchRoot.total U (side M N x.1) (side M N y.1) x.2 y.2 J,?_⟩
  exact (BatchRoot.paid U _ _ _ _ a m d r S (both M N left right x.1)).trans (BatchFee.product w top)

theorem ask_ok : (relation U (side M N)).Correct
    (BatchBook.erase (ask U M N a m d w top left right)) :=
  relation_correct U a m d (side M N)

abbrev classes := (relation U (side M N)).Class

def chooseEq : DecidableEq (classes U M N) :=
  (relation U (side M N)).decideEq _ (ask_ok U M N a m d w top left right)

def ledger (r : G) (S : List G) : Ledger G n (BatchFee.step c) ε :=
  letI := chooseEq U M N a m d w top left right
  BatchBook.book (relation U (side M N)) (rows V false) (rows V true)
    (ask U M N a m d w top left right) a w r S
end QIso.BatchAll

