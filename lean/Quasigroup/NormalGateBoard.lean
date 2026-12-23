import Quasigroup.NormalGateDegrees

/-! All the kernel restriction reads fit in one additional comparison charge. The list used in this calculation is the one in the joint supply. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NormalGate
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open KnownBoard
set_option maxHeartbeats 2500000
variable (w : Room n c ε)

variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List D.joint) (gen : groupOf S = ⊤)
    (count : Nat.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ KnownBoard.allowance n c ε)
    (len : V.length ≤ n) (few : S.length ≤ 6*costLog n^2)
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 16800

def bill : ℕ :=
  letI := action D α
  charge (matrices D) (MatrixMeet.first (axes l)) (base l V)
    (Nat.card (Tuple (axes l))) (Nat.card (Domain α l)) S

include law ok gen count room mass len few w in
theorem covered : (bill D V S : ℝ) ≤ fee n c ε := by
  letI := action D α
  have a := budget (matrices D) _ _ _ _ le_rfl le_rfl (MatrixMeet.first_ok _)
    (based D V ok) gen (on_tuples D law)
  have h := uniform (two w) (first w room) (combined w room V len)
    (rows w room) ((degree w.big count room).trans (capacity w))
    (few.trans (absorb w (AxisLift.reserve w))) (absorb w (branches w D law mass))
  exact (Nat.cast_le.mpr (a.trans h)).trans (width_fee w)

include law ok gen count room mass len few w in
theorem package (extra : ℕ)
    (paid : (extra:ℝ) ≤ ((6*costLog n^2:ℕ):ℝ)*fee n c ε) :
    ((extra + bill D V S : ℕ):ℝ) ≤ (((6*costLog n^2:ℕ):ℝ)+1)*fee n c ε := by
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add paid (covered w D law V ok S gen count room mass len few)

end QIso.NormalGate

