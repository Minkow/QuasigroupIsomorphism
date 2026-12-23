import Quasigroup.VectorModelDomain
import Quasigroup.VectorModelBounds
import Quasigroup.VectorModelCRT
import Quasigroup.PrimePass

/-! The same column model admits a prime-field solver. This option consumes a policy on live subgroups. The reference solver is independent of that policy. -/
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

noncomputable def scheduled (cop : Pairwise fun i j => (m i).Coprime (m j))
    (room : Nat.card G ≤ 2^a) (limit : Nat.card X ≤ M)
    (r : Adic.PrimePowers m d) : Solver c (project m) f h := by
  letI := finite (PhaseScan.positions (∏ k, m k) B S)
  rw [project_eq cop]
  intro y U q
  exact Shifts.planFor (P := device c) (cop := cop)
    (b := paint (∏ k, m k) B S f) (c := paint (∏ k, m k) B S h)
    pol ok ((domain c).trans room) ((rows_le (n := ∏ k, m k) (B := B) (S := S)).trans limit) r q

end QIso.VectorModel

