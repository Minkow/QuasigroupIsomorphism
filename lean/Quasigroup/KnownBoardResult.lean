import Quasigroup.KnownBoardWindow
import Quasigroup.IsolationCompress

/-! A deterministic output specification with separate degree and request counters. The local solution is evaluated on the instance and policy supplied by the structural construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}

open PositionScan

structure Result (W : Board G) (n c : ℕ) (ε : ℝ) where
  receipt : Receipt G
  inner : ℕ
  log : DigitTrace.Log (inner + receipt.digits) (ShearBill.prices (costLog n) (tableZ n ε) 2)
  correct : (reply receipt.answer).Correct W.Match
  length : ∀ g L, receipt.answer = some (g,L) → L.length ≤ 10 * costLog n ^ 2
  slots : inner ≤ ShearBill.available (2*costLog n) * receipt.terminal
  bound : (ShearBill.total receipt.terminal log : ℝ) ≤ fee n c ε

namespace Result
variable {W : Board G} (r : Result W n c ε)

def answer : W.Answer := ⟨r.receipt.answer,r.correct⟩
def weight := ShearBill.total r.receipt.terminal r.log

theorem parts :
    r.weight = r.receipt.terminal + (r.inner + r.receipt.digits) +
      r.log.fees.sum + r.log.detail.requests + r.log.detail.work := rfl

theorem paid : (r.weight : ℝ) ≤ fee n c ε := r.bound

end Result

end QIso.KnownBoard

