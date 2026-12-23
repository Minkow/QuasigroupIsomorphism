import Quasigroup.FibreEntryInput
import Quasigroup.BatchFeeRate

/-! For reconstruction counts it suffices to bound the two ambient groups at entry. An arbitrary permutation uses at most n symbols. The active order uses the smaller independent coordinate bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreEntry
open Glue Glue.Family Short Equiv Outline Gluing.Patch
universe u v w
variable {α β G δ : Type u} [Fintype α] [Group G] [Finite G]
    {P : Table α} {V : Family P} {n l k : ℕ} (U : Base V G)
    (Q : Table β) (c : Follow.Ink δ) (i : α → δ) (j : β → δ) (e : α ≃ β)
    (small : BatchSeed.Cap V k) (lim : Fintype.card α ≤ 2^l) (f : Perm α)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 19000
variable (L : List (G × Perm α)) (gen : groupOf L = U.single (source c i))
    (big : 2 ≤ n) (room : Fintype.card α ≤ n)
open Clifford KnownBoard

def exponent (n : ℕ) := 6*costLog n*costLog n + costLog n*n

include big room in
omit [Group G] [Finite G] in
theorem symmetric : Nat.card (Perm α) ≤ 2^(costLog n*n) := by
  rw [Nat.card_perm,Nat.card_eq_fintype_card,pow_mul]
  exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (room.trans (binary big)) _).trans
    (Nat.pow_le_pow_right (by positivity) room))

variable (order : Nat.card G ≤ 2^(6*costLog n*costLog n))

include order in
omit [Group G] [Finite G] in
theorem group : Nat.card G ≤ 2^exponent n :=
  order.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

include big room order in
theorem lift : Nat.card (U.single (source c i)) ≤ 2^exponent n := by
  refine (Nat.card_le_card_of_injective _ (U.single (source c i)).subtype_injective).trans ?_
  rw [Nat.card_prod,exponent,pow_add]
  exact Nat.mul_le_mul order (symmetric big room)

variable (A : FibreAction.Board G) (faithful : A.Based) (size : A.degree ≤ n+n^2)

variable (v : FibreDrive.Service (FibreEntry.entry U Q c i j e small lim f)
  (U.single (source c i)) n k (FibreAction.maximum n k))
include order in
theorem scans :
    (execute U Q c i j e small lim f L gen big room A faithful size v).calls.sum ≤
      (2 + 6*(costLog n*k*n))*(exponent n+2) := by
  have y := FibreDrive.total (initial U Q c i j e small lim f L gen big room)
    v (FibreAction.frame U Q c i j e small lim f A faithful big room size)
    _ (group order) (lift U c i big room order)
  rw [Nat.log2_eq_log_two (n := 2^exponent n),Nat.log_pow (by decide : 1 < 2)] at y
  exact y.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (FibreAction.active U c i small big room)) _))

end QIso.FibreEntry

