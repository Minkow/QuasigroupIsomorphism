import Quasigroup.WideBoardDomain

/-! Use the larger visible base only in the two cardinality estimates of the subgroup search. All volume and index estimates remain at the original table order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤) (w : NameBoard.Ready n c ε)
    (count : Nat.card α ≤ n+n^2) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ KnownBoard.allowance n c ε)
    (len : V.length ≤ n+n^2) (few : S.length ≤ 6*costLog n^2)
set_option maxHeartbeats 5100000

open NormalGate

include law ok gen count room mass len few w in
theorem covered : (bill D V S : ℝ) ≤ fee n c ε := by
  letI := KnownBoard.action D α
  let v := w.core
  have a := NormalGate.budget (KnownBoard.matrices D) _ _ _ _ le_rfl le_rfl
    (MatrixMeet.first_ok _) (based D V ok) gen (on_tuples D law)
  have h := uniform (two v) (first v room) ((base_length v.big room V len).trans (capacity v))
    (rows v room) ((domain v.big room count).trans (capacity v))
    (few.trans (absorb v (AxisLift.reserve v))) (absorb v (branches v D law mass))
  exact (Nat.cast_le.mpr (a.trans h)).trans (width_fee v)

include law ok gen count room mass len few w in
theorem package (extra : ℕ)
    (paid : (extra:ℝ) ≤ ((6*costLog n^2:ℕ):ℝ)*fee n c ε) :
    ((extra + bill D V S : ℕ):ℝ) ≤ (((6*costLog n^2:ℕ):ℝ)+1)*fee n c ε := by
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add paid (covered D law V ok gen w count room mass len few)

end QIso.WideBoard

