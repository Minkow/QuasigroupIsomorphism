import Quasigroup.AxisStepsProgram

/-! A matched prime is small because it already pays for a whole high-rank row in the original vector-space volume. No row count is substituted for a dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000


variable (P : Parameters c d z L B) (vol : PrimeCuts.volume D ≤ 2^(L*d))
include vol P in
theorem prime_width (E : ∀ i, (D i).Answer (rankCut d z)) (x : rows D E) :
    primeAt D E x ≤ 2^(L*z) := by
  let i := x.1
  letI : Nonempty (E i).A.I := ⟨x.2⟩
  have l : rankCut d z ≤ (D i).d :=
    (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (E i).A.few
  have h : (D i).p^(rankCut d z) ≤ 2^(L*d) :=
    (Nat.pow_le_pow_right (Fact.out : (D i).p.Prime).pos l).trans ((PrimeCuts.one D i).trans vol)
  have dp : 0 < d :=
    (Nat.mul_pos (Nat.succ_pos _) P.positive).trans_le P.rank
  apply (Nat.pow_le_pow_iff_left dp.ne').mp
  change (D i).p^d ≤ _
  apply (Nat.pow_le_pow_right (Fact.out : (D i).p.Prime).pos (rounded P.positive).1).trans
  rw [pow_mul,←pow_mul 2,show L*z*d = L*d*z by rw [Nat.mul_right_comm],pow_mul 2]
  exact Nat.pow_le_pow_left h z

theorem active_size {p r t : ℕ} (prime : p ≤ 2^(L*z)) (base : r ≤ t*d) :
    p^r ≤ 2^((L*t)*z*d) := by
  refine (Nat.pow_le_pow_left prime _).trans ?_
  rw [←pow_mul,show L*t*z*d = L*z*(t*d) by rw [Nat.mul_right_comm L t,Nat.mul_assoc]]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ base)

end QIso.AxisProduct

