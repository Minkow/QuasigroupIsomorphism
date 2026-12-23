import Quasigroup.VectorModelScheduled
import Quasigroup.LiftMeterSolver

/-! The prime schedule retains its state, number of calls, and equality of the two budgets on successful answers. Dependence on the supplied policy remains explicit. -/
set_option autoImplicit false
namespace QIso.VectorModel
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
noncomputable def measured (cop : Pairwise fun i j => (m i).Coprime (m j))
    (room : Nat.card G ≤ 2^a) (limit : Nat.card X ≤ M)
    (r : Adic.PrimePowers m d) :
    Meter (device c) (project m) (paint (∏ k, m k) B S f) (paint (∏ k, m k) B S h)
      (∑ k, r.e k) := by
  letI := finite (PhaseScan.positions (∏ k, m k) B S)
  rw [project_eq cop]
  constructor
  intro u U q
  exact Action.CoarseAnswer.scheduled pol ok q ((domain c).trans room)
    ((rows_le (n := ∏ k, m k) (B := B) (S := S)).trans limit) r

end QIso.VectorModel

