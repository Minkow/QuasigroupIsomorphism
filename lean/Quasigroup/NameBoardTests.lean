import Quasigroup.NameBoardColors
import Quasigroup.NameBoardPaint

/-! Two kinds of concrete board calls suffice. Each exposes the charge incurred by the very comparison returning the coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}
variable [Finite G] (a : Model G l n) (w : Ready n c ε) (law : Laws.{u} c)
variable {X : Type u} [MulAction G X]

structure Tests (G X : Type u) (n c : ℕ) (ε : ℝ) where
  item : G → List G → X → X → Shot G n c ε
  leaf : List G → List X → (X → Bool) → (X → Bool) → Shot G n c ε

def Tests.erase (T : Tests G X n c ε) : Records.Procedures G X :=
  ⟨fun r S x y => (T.item r S x y).state,fun S D f h => (T.leaf S D f h).state⟩

open scoped Pointwise
variable [Fintype X] [DecidableEq X] (cap : Nat.card X ≤ limit n ε)

def tests : Tests G (Finset X) n c ε :=
  ⟨single a w law cap,colors a w law⟩

theorem exact :
    Records.Exact (tests a w law cap).erase (2^((2+cut n ε)*costLog n)) := by
  refine ⟨single_ok a w law cap,?_⟩
  intro S D inv small f h
  exact colors_ok a w law S D f h inv (small.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold width; omega))))

end QIso.NameBoard

