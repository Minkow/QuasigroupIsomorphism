import Quasigroup.BatchAllWitness
import Quasigroup.BatchAllSearch

/-! Choose a base element from the computed coset, then recover its row witnesses once. Both bills are retained even when the result is empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (d : Display U) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (left : Cap V M k) (right : Cap V N k)

inductive Pick (U : Family.Base V G) (M N : Side α D) (n c : ℕ) (ε : ℝ)
  | denied (fail : ¬ ∃ g, all U M N g)
  | found (g : G) (h : Witness U M N g n c ε)

variable {U M N}

def pick (result : Result U M N n c ε) : Pick U M N n c ε := by
  have p := result.ok
  cases h : result.state with
  | none =>
    rw [h] at p
    exact .denied (Reply.rejected.mp p)
  | some z =>
    obtain ⟨g,L⟩ := z
    rw [h] at p
    exact .found g (extract a m d w top left ((p g).mpr (Motion.base g L)))

def Pick.amount : Pick U M N n c ε → ℕ
  | .denied _ => 0
  | .found _ h => h.spent

omit [Fintype α] in
theorem Pick.bound (z : Pick U M N n c ε) : (z.amount:ℝ) ≤ n * fee n (BatchFee.step c) ε := by
  cases z with
  | denied _ =>
    rw [Pick.amount,Nat.cast_zero]
    unfold fee
    positivity
  | found g h => exact h.paid

structure Selection (U : Family.Base V G) (M N : Side α D) (n c : ℕ) (ε : ℝ) where
  choice : Pick U M N n c ε
  spent : ℕ
  paid : (spent:ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε + n * fee n (BatchFee.step c) ε

variable (U M N) (S : List G) [Finite G] (order : Nat.card G ≤ 2^(6*costLog n*costLog n))
    (start : groupOf S = ⊤) (sizeM : sized V M k)

def select : Selection U M N n c ε :=
  let r := search U M N a m d w top S order start sizeM
  let y := pick a m d w top (cap_of_sized M sizeM) r
  ⟨y,r.spent + y.amount,by rw [Nat.cast_add]; exact add_le_add r.paid y.bound⟩

end QIso.BatchAll

