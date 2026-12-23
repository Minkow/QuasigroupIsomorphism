import Quasigroup.KnownSweepPass

/-! One comparison per multiplication layer. The layer at stabilization is tested as well. Equality with the reference algorithm is asserted only on the read relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
variable (D : Run (Perm α) A B)
variable (h : PointCode.Packet D l n c ε) (P Q : Table α)

def build : (i : ℕ) → Pass (layer P A i) (layer Q B i) l n c ε
  | 0 => Pass.start D h
  | i+1 => (build i).advance law w count room P Q

theorem build_reads (f : Perm α) (i : ℕ) :
    (build law w count room D h P Q i).current.Reads f ↔
      (D.iterate P Q Run.member Run.member_ok i).Reads f := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => rw [build,Pass.advance_reads,Run.iterate,Run.step_iff,ih]

theorem build_count (i : ℕ) :
    (build law w count room D h P Q i).book.calls.length = i ∧
    (build law w count room D h P Q i).book.tries = 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [build]
    simp only [Pass.advance,Book.add,Book.one,List.length_append,List.length_cons,
      List.length_nil,zero_add,add_zero,ih.1,ih.2,true_and]

def expand : Pass (P.gen A) (Q.gen B) l n c ε :=
  (build law w count room D h P Q (Nat.card α+1)).cast (stationary _ _ (Nat.le_succ _))
    (stationary _ _ (Nat.le_succ _))

theorem expand_reads (f : Perm α) :
    (expand law w count room D h P Q).current.Reads f ↔
      D.Reads f ∧ Run.Product P Q (P.gen A) f := by
  simp only [expand,Pass.cast,Run.reads_change,build_reads]
  rw [← D.full_iff P Q Run.member Run.member_ok,Run.full,Run.reads_change]

end QIso.KnownSweep

