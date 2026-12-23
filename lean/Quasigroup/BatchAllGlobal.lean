import Quasigroup.BatchAllItem
import Quasigroup.BatchAllAssemble

/-! The record reduction returns precisely the original parameters with a separate valid local witness for every source name. The order hypothesis applies to the base group only. -/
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
variable [Finite G] (r : G) (S : List G)
  (order : Nat.card G ≤ 2^(6*costLog n*costLog n))

include m in
theorem size (b : Bool) : (rows V b).length ≤ 2^(2*costLog n) := by
  rw [rows,List.length_map,Finset.length_toList,Finset.card_univ,←Nat.card_eq_fintype_card]
  exact (names_cap m).trans ((binary m.big).trans (Nat.pow_le_pow_right (by decide) (by omega)))

include order in
theorem global :
    let u := ledger U M N a m d w top left right r S
    (reply u.run.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ all U M N g) ∧
      u.run.nodes + u.run.comparisons ≤ NameBoard.calls n ε ∧
      (u.total:ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε := by
  letI := chooseEq U M N a m d w top left right
  have sub := (Nat.card_le_card_of_injective _ (groupOf S).subtype_injective).trans order
  have t := BatchBook.answer (relation U (side M N)) (rows V false) (rows V true)
    (ask U M N a m d w top left right) (ask_ok U M N a m d w top left right) a w r S sub
    (size m false) (size m true)
  exact ⟨fun g => (and_congr Iff.rfl (family U M N g).symm).trans (t.1 g),t.2,
    BatchFee.charge w _ t.2⟩
end QIso.BatchAll

