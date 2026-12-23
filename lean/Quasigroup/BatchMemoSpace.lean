import Quasigroup.BatchMemoBill
import Quasigroup.BatchAllPick

/-! There are two tagged copies of the names. The two tags remain distinct even when the source is compared with itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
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

open BatchAll
variable (start : groupOf S = ⊤) (sizeM : sized V M k)
    (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

include m in
theorem card : Fintype.card (Key V) ≤ 2*n := by
  rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
      Nat.card_congr Equiv.ulift,Nat.card_eq_fintype_card,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (names_cap m)

include m in
omit [Finite G] in
theorem setup (p : BatchBook.Item G (Key V) n c ε) :
    (cost (table p S member):ℝ) ≤ (2*(n:ℝ))^2 * fee n c ε := by
  have t : (Fintype.card (Key V):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast card (V := V) m
  exact (charge p S member).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) t _) (by unfold fee; positivity))

end QIso.BatchMemo

