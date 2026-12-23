import Quasigroup.KnownBoardSize

/-! The common kernel can be large even after restriction. Its absolute size uses the group-order parameter, independent of the number of explicit positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable (D : Cover G (space l).T)

open Factors Geometry Clifford PrimeCuts
variable [Finite G] (J : Subgroup D.joint) (big : 2 ≤ n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
include big size

theorem group_order : Nat.card D.joint ≤ 2^(6*costLog n^2) := by
  apply of_log Nat.card_pos
  have h := log_upper big
  have p : 1 ≤ (costLog n:ℝ) := by
    have a : 1 ≤ costLog n := Nat.succ_pos _
    exact_mod_cast a
  have a := pow_le_pow_left₀ (logCount_nonneg n) h 2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact size.trans (by nlinarith)

theorem tiny : Nat.card (start (inside D J)) ≤ 2^(6*costLog n^2) :=
  (Nat.card_le_card_of_injective _ (start (inside D J)).subtype_injective).trans
    ((Nat.card_le_card_of_injective _ J.subtype_injective).trans (group_order D big size))

end QIso.KnownBoard

