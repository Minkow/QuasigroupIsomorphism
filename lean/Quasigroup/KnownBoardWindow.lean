import Quasigroup.KnownBoardOrder
import Quasigroup.ShearBillOrder
import Quasigroup.SolubleCut
import Quasigroup.PrimeBridgeLaw
import Quasigroup.MarotiConclusion

/-! A single numerical window suffices for all ordinary comparisons. The envelope can be constant because the matrix volume and action degree are bounded independently of the number of recorded axes. -/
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

open Filter

structure Window (n c : ℕ) (ε : ℝ) : Prop where
  big : 2 ≤ n
  positive : 0 < ε
  small : ε < margin 0
  setup : RootScan.Setup 10 0 c 2 n ε
  enough : AxisPlan.Fits 10 0 n ε

theorem eventually_window (c : ℕ) (pos : 0 < ε) (small : ε < margin 0) :
    ∀ᶠ n : ℕ in atTop, Window n c ε := by
  filter_upwards [eventually_ge_atTop 2,
    RootScan.eventually_setup 10 0 c 2 (by decide) pos small,
    AxisPlan.eventually_fits 10 0 pos small] with n h r u
  exact ⟨h,pos,small,r,u⟩

theorem fits (n : ℕ) (ε : ℝ) : 10 ≤ envelope 10 0 (tableZ n ε) (costLog n) := by
  simp [envelope]

structure Laws (c : ℕ) : Prop where
  classicalGroups : ClassicalFacts.{u,u,u} c
  permutation : PrimitiveSize.{u}
  pair : PairGeneration.{u}
  outer : Factors.Schreier.{u}

def exponent (n : ℕ) (ε : ℝ) := (Real.logb 2 n)^((2:ℝ)-ε)

def fee (n c : ℕ) (ε : ℝ) : ℝ := 2^(ShearBill.coefficient 2 c * exponent n ε)

end QIso.KnownBoard

