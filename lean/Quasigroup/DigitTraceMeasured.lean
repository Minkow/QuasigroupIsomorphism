import Quasigroup.DigitTraceTransport
import Quasigroup.DigitTraceSchedule
import Quasigroup.VectorModelMeasured

/-! The fee list of a vector layer is computed on the exact subgroup supplied by the coarse comparison, in the same Chinese remainder coordinates. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open VectorModel CallCost
open Shifts Short FlagScan Separation
universe u
variable {G : Type u} [Group G] [Finite G] {X : Type u} [MulAction G X]
    [DecidableEq X] [Fintype X] {S : List G} {B : Deck X}
    {K : Type} [Fintype K] {m : K → ℕ} [∀ k, NeZero (m k)] [NeZero (∏ k, m k)]
    (c : Certified (∏ k, m k) B S) (f h : X → ℕ)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {a d M : ℕ} (pol : Adic.Policy G a d M)
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 160000

open LiftMeter

variable (cop : Pairwise fun i j => (m i).Coprime (m j))
    (room : Nat.card G ≤ 2^a) (limit : Nat.card X ≤ M) (r : Adic.PrimePowers m d)
    {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 2490000
set_option synthInstance.maxHeartbeats 229000
set_option synthInstance.maxSize 12000

def measuredLog : MeterLog (VectorModel.measured c f h ok pol cop room limit r) l := by
  letI := finite (PhaseScan.positions (∏ k, m k) B S)
  have t := (domain c).trans room
  have le := (rows_le (n := ∏ k, m k) (B := B) (S := S)).trans limit
  let T : Meter (device c) (Shifts.CRT.read m cop) (paint (∏ k, m k) B S f)
      (paint (∏ k, m k) B S h) (∑ k, r.e k) :=
    ⟨fun q => Action.CoarseAnswer.scheduled pol ok q t le r⟩
  let v : MeterLog T l := by
    intro u L q
    exact scheduled pol ok q t le r guide
  intro u L q
  exact move (project_eq cop) T (@v) q

end QIso.DigitTrace

