import Quasigroup.FibreLinkUnary
import Quasigroup.FibreLinkAnchors

/-! Both kinds of projection use the same family-transport operation. Only the individual comparison carried by a record changes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
open Glue.Family FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} (C : Call V a b O)
def Index (V : Family P) (a : ℕ) : Mode → Type u
  | .base => V.Strip a
  | .unary => V.Names

instance indexSmall (i : Mode) : Finite (Index V a i) := by
  cases i <;> unfold Index <;> infer_instance

def graph : (i : Mode) → Matrix C.G (Index V a i) (Index V a i)
  | .base => rows C.B
  | .unary => axes C.D C.B

theorem reads (i : Mode) (g : C.G) : (graph C i).covers g ↔ g ∈ projected C i := by
  cases i with
  | base => exact base C.B g
  | unary =>
    letI : Nonempty V.Names := ⟨V.zero⟩
    exact unary C.D C.B C.moves g

theorem size (i : Mode) (big : 2 ≤ n) (lim : Fintype.card α ≤ n) (pos : 1 ≤ a) :
    Nat.card (Index V a i) ≤ n^(2*a) := by
  cases i with
  | base =>
    change Nat.card (V.Strip a) ≤ _
    rw [pow_mul]
    exact (V.lines _).trans (Nat.pow_le_pow_left
      ((Nat.add_le_add_right lim 1).trans (RowCost.n_one big)) _)
  | unary => exact (V.index_count.trans lim).trans (Nat.le_self_pow (by omega) _)
end QIso.FibreLink

