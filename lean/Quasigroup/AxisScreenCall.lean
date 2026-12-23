import Quasigroup.AxisScreenResidual
import Quasigroup.FibreResidualEvaluate

/-! Apply the estimate to the actual returned subgroup. Only one slot, of order at most n^k, enters each screen. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

open FibreResidual
variable {b h : ℕ}

def finish (size : Fintype.card α ≤ n) (t : Input C T n k)
    (big : 2 ≤ n) (weight : costLog n*k ≤ b) (depth_ok : 3*(2*h+1) ≤ depth n ε)
    (r : Adic.Prepared (perm (M.laws f) S (depth n ε)) a b)
    (cov : ∀ v ∈ r.tests, Covered v a (costLog n) b h) :
    FibreLeaf.Small s.fibre := by
  letI : Subsingleton (f.E V.zero) := (f.e _).injective.subsingleton
  refine solution (M.laws f) S (depth n ε) s (f.retains C.keep) (size.trans (binary big))
    (fun i _ => ?_) depth_ok r cov
  refine (FibreSlot.cap t f i).trans ((Nat.pow_le_pow_left (binary big) _).trans ?_)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) weight

end QIso.AxisScreen

