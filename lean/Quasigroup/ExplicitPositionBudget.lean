import Quasigroup.ExplicitPositionRestrict

/-! One budget covers all support rows, all residual subgroups and both stages of the computation. It charges the input space once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
open FlagRun
variable [Fintype I]

structure Budget (A : I → Axis.{u}) (a d : ℕ) : Prop where
  room : Room d (size d)
  total : Nat.card (Tuple A) ≤ 2^d
  count : (Fintype.card I:ℝ) ≤ (d:ℝ)^σ
  primes : Real.logb 2 (modulus A) ≤ (d:ℝ)^σ
  copies : a+1 ≤ size d

theorem Budget.ready (b : Budget A a d) :
    (configure d (modulus A) (size d)).Ready A (Nat.card (Points A a)) :=
  b.room.ready (squarefree A) (divisor A) (modulus_bound A b.primes)
    (Nat.cast_le.mp (b.count.trans (Nat.le_ceil _))) b.total (population b.total b.copies)

theorem Budget.cells (b : Budget A a d) :
    Nat.card X * (DiagonalAction.tuples A a).length ≤ Nat.card X * 2^(d*(2*size d)) := by
  apply Nat.mul_le_mul_left
  rw [DiagonalAction.total,← Copies.volume]
  exact population b.total b.copies

namespace Model
variable (M : Model C X A a) (r : C) (S : List C) (c e : X → Z)

abbrev Search (d : ℕ) := Plan A (M.encoded S c) (M.encoded S (target r e))
  (configure d (modulus A) (size d))

def build (b : Budget A a d) : M.Search r S c e d := plan b.ready _ _

variable (T : ∀ i, MatrixMeet.Solver (A i))
    (P : M.Search r S c e d) (D : P.Data)

def out := M.lift T r S (P.answer D (FlagRun.start A))
def nodes := (P.tree D (FlagRun.start A)).nodes
def calls := M.charge T S (P.answer D (FlagRun.start A))

theorem nodes_bound (b : Budget A a d) :
    (M.nodes r S c e P D:ℝ) ≤ 2^(23*(d:ℝ)^((2:ℝ)-σ)) :=
  (specification b.room b.ready P D).nodes

theorem calls_bound :
    M.calls r S c e T P D ≤ ∑ i, (Nat.card (A i).V)^10 :=
  M.charge_bound T S _

theorem output (b : Budget A a d) :
    (reply (M.out r S c e T P D)).Correct (residual r S c e) :=
  M.correct T r S c e (specification b.room b.ready P D).exact

end Model

end QIso.ExplicitPosition

