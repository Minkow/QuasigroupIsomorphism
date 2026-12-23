import Quasigroup.KnownBoardCut
import Quasigroup.ZDensity

/-! Use the same floor as the global search. The additional eventual conditions absorb the fixed composition-factor constant and one iterated logarithm. -/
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
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Geometry Filter
variable {x y q : ℝ}

def factor (c : ℕ) := 5 * tableConstant (c:ℝ)

structure Room (n c : ℕ) (ε : ℝ) : Prop extends Window n c ε where
  ready : ZScale.Ready n (tableZ n ε)
  ample : factor c ≤ tableZ n ε
  logs : Real.logb 2 (Real.logb 2 n) ≤ tableZ n ε

theorem floor_lower (x : ℝ) : x < (⌊x⌋₊ : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem eventually_room (c : ℕ) (ep : 0 < ε) (sm : ε < margin 0) :
    ∀ᶠ n : ℕ in atTop, Room n c ε := by
  have f := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : ε ≤ 1/15 := sm.le.trans ((narrow 0).trans (by norm_num [τ]))
  filter_upwards [eventually_window c ep sm,ZScale.eventually_ready ep h,
    ((tendsto_rpow_atTop ep).comp f).eventually (eventually_ge_atTop (factor c + 1)),
    f.eventually (Budget.bits_dominated ep)] with n w r a b
  have p : factor c+1 ≤ (Real.logb 2 n)^ε := a
  have m : 1+Real.logb 2 (Real.logb 2 n) ≤ (Real.logb 2 n)^ε := b
  have k : (Real.logb 2 n)^ε < (tableZ n ε:ℝ)+1 := floor_lower _
  exact ⟨w,r,by linarith,by linarith⟩

namespace Room
variable (w : Room n c ε)
include w

theorem large : 16 ≤ (tableZ n ε:ℝ) :=
  Nat.ofNat_le_cast.mpr ((by decide : 16 ≤ (10:ℕ)^36).trans w.ready.largeZ)

theorem raised : (Real.logb 2 n)^ε ≤ (tableZ n ε:ℝ)^2 := by
  have h : (Real.logb 2 n)^ε < (tableZ n ε:ℝ)+1 := floor_lower _
  nlinarith [w.large]

end Room

end QIso.KnownBoard

