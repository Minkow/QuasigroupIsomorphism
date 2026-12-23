import Quasigroup.AxisReturnStage

/-! Discharge every marked residual test by the ternary detector and return the measured lifted answer. No assumption of a soluble residual action occurs here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 462000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

open AxisScale FibreResidual

include p in
theorem weight : costLog n*k ≤ tableZ n ε^8*costLog n^2 := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (p.top.trans (Nat.pow_le_pow_right (window p.w).positive (by decide)))
    (Nat.le_self_pow (by decide) _)

def solved : Counted s.fibre (tariff p size room A f S M s) (unitCost n ε) := by
  let u := (prepared p size room A f S M s).joint
  letI : Subsingleton (f.E V.zero) := (f.e _).injective.subsingleton
  let r := charged p size room t A f S M ne s
  refine AxisScale.resolve (M.laws f) S (depth n ε) (f.retains C.keep)
    (size.trans (binary p.w.core.big)) (fun i _ => ?_) (window p.w).detector s
    u.cover.point u.cover.onto (front A f S M) (faithful A f S M) u.keys u.generate r
  refine (FibreSlot.cap t f i).trans ((Nat.pow_le_pow_left (binary p.w.core.big) _).trans ?_)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (weight p)

end QIso.AxisReturn

