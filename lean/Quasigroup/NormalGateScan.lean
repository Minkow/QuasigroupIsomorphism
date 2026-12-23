import Quasigroup.NormalGateMaximum
import Quasigroup.IsolationSweep
import Quasigroup.OrbitActual

/-! The public scan does not take an index or any group-theoretic certificate as input. Its large binary stopping bound does not enter the number of membership tests. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open Schreier Isolation

def trial (member : G → List G → Bool) (S T : List G) (b : ℕ) :=
  Isolation.sweep (check member S T b) S member (2^(b+1))

def queries (member : G → List G → Bool) (S T : List G) (b : ℕ) :=
  trialCost (check member S T b) S (2^(b+1))

variable [Finite G] {J : Subgroup G} (h : Restriction N J)
  {member : G → List G → Bool} (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤) (span : groupOf T = N)

include h yes room gen span

theorem passes (g : G) : check member S T b g = true ↔ g ∈ J :=
  (correct yes room gen T g).trans (h.test T span g).symm

omit h yes gen span in
theorem bound (J : Subgroup G) : J.index ≤ 2^(b+1) :=
  (Nat.le_of_dvd Nat.card_pos ⟨_,J.index_mul_card.symm⟩).trans room.le

theorem same :
    trial member S T b = (traverse gen (passes h yes room gen span) yes
      (le_rfl : J.index ≤ J.index)).lists := by
  exact sweep_eq gen (passes h yes room gen span) yes le_rfl (bound room J)

theorem few :
    (trial member S T b).1.length ≤ J.index := by
  rw [same h yes room gen span]
  exact (traverse gen (passes h yes room gen span) yes le_rfl).few

theorem traffic :
    queries member S T b ≤ (J.index+1)*(2*S.length*J.index*J.index) ∧
      (raw (check member S T b) S (trial member S T b).1).length ≤ 2*S.length*J.index := by
  have a := few h yes room gen span
  exact ⟨actual_queries a,by rw [raw_count]; exact Nat.mul_le_mul_left _ a⟩

end QIso.NormalGate

