import Quasigroup.BatchRootPrice
import Quasigroup.NameVisitInvoice

/-! Only the numerical ceiling for the record ledger changes. All structural calls retain the original parameter and the original group hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchFee
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

def step (c : ℕ) := max c 6 + 1

theorem gap (c : ℕ) : ShearBill.coefficient 2 (step c) = ShearBill.coefficient 2 c + 32 := by
  have j : Factors.Common.exponent (step c) = Factors.Common.exponent c + 1 := by
    unfold Factors.Common.exponent step
    omega
  unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
  rw [j]
  push_cast
  ring

variable (w : NameBoard.Ready n c ε)
include w

theorem roots (u : k ≤ tableZ n ε ^ 6) : Real.logb 2 n * k ≤ KnownBoard.exponent n ε := by
  let z := (tableZ n ε:ℝ)
  let d := Real.logb 2 n
  have e : 16 ≤ z := w.core.large
  have t : z^15 ≤ d := w.core.ready.fit
  have p : 0 < d := zero_lt_one.trans_le (Entropy.Window.lg_ge w.core.big)
  have h : (k:ℝ) ≤ z^6 := by unfold z; exact_mod_cast u
  have a : (k:ℝ)*d^ε ≤ d :=
    (mul_le_mul h w.core.raised (by positivity) (by positivity)).trans
      (by rw [←pow_add]; exact (pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 6+2 ≤ 15)).trans t)
  change d * k ≤ d ^ ((2:ℝ)-ε)
  rw [Real.rpow_sub p,Real.rpow_two,le_div_iff₀ (by positivity),mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left a p.le

theorem tuples (u : k ≤ tableZ n ε ^ 6) :
    ((n^k:ℕ):ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε := by
  have l := w.core.big
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_pow,←Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) p,
    ←Real.rpow_mul_natCast (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (roots w u)
end QIso.BatchFee

