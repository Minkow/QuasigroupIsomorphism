import Quasigroup.NameRoundsClasses

/-! All actual row types have polynomial cardinality. Only their orbit lists require the larger envelope. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
open NameBoard KnownBoard Clifford PrimeCuts Carry

structure Bounds (A : Profile P V) (B : Profile Q W) (n : ℕ) : Prop where
  big : 2 ≤ n
  source : Fintype.card α ≤ n
  target : Fintype.card β ≤ n
  vector : Nat.card V ≤ 2^(2*costLog n)

namespace Bounds
variable (h : Bounds A B n)
include h

theorem lhs (j : ℕ) : Nat.card (Index A j) ≤ 2^(2*costLog n) :=
  (size A j).trans (h.source.trans ((binary h.big).trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

theorem rhs (j : ℕ) : Nat.card (Index B j) ≤ 2^(2*costLog n) :=
  (size B j).trans (h.target.trans ((binary h.big).trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

omit h in
theorem fits (ε : ℝ) : 4 * 2^(4*costLog n) ≤ NameBoard.limit n ε := by
  change 2^2 * 2^(4*costLog n) ≤ _
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [NameBoard.width,Nat.add_mul]
  unfold costLog
  omega

theorem start_cap [Finite V] (ε : ℝ) :
    Nat.card (Start V) ≤ NameBoard.limit n ε := by
  rw [Start,Nat.card_sum,Nat.card_unique]
  have e := h.vector.trans (Nat.pow_le_pow_right (by decide)
    (show 2*costLog n ≤ 4*costLog n by omega))
  exact le_trans (by
    have p : 0 < 2^(4*costLog n) := by positivity
    omega) (fits ε)

theorem more_cap (ε : ℝ) (j : ℕ) :
    Nat.card (More (Index A j)) ≤ NameBoard.limit n ε := by
  rw [More,Nat.card_sum,Nat.card_prod,Nat.card_prod,slots]
  have u := h.lhs j
  have e : Nat.card (Index A j) * Nat.card (Index A j) ≤ 2^(4*costLog n) :=
    (Nat.mul_le_mul u u).trans (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have s := u.trans (Nat.pow_le_pow_right (by decide)
    (show 2*costLog n ≤ 4*costLog n by omega))
  exact le_trans (by omega) (fits ε)
end Bounds

end QIso.NameRounds

