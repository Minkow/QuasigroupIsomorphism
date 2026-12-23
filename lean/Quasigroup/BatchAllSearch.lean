import Quasigroup.BatchAllGlobal

/-! Check the target root bound and then ask for the full set of feasible base elements. Failure of the guard uses only the source size hypothesis. -/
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
variable [Finite G] (r : G) (S : List G)
  (order : Nat.card G ≤ 2^(6*costLog n*costLog n))

structure Result (U : Family.Base V G) (M N : Side α D) (n c : ℕ) (ε : ℝ) where
  state : State G
  spent : ℕ
  ok : (reply state).Correct (all U M N)
  paid : (spent:ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε

variable (start : groupOf S = ⊤) (sizeM : sized V M k)

def search : Result U M N n c ε := by
  by_cases p : guard V N k = true
  · let x := cap_of_sized M sizeM
    let y := (guard_iff N).mp p
    let L := ledger U M N a m d w top x y 1 S
    have h := global U M N a m d w top x y 1 S order
    refine ⟨L.run.answer,L.total,fun g => ?_,h.2.2⟩
    have e : g ∈ coset 1 (groupOf S) := by
      rw [start]
      exact Subgroup.mem_top _
    exact (and_iff_right e).symm.trans (h.1 g)
  refine ⟨none,0,Reply.rejected.mpr (fun ⟨g,b⟩ => too_large U M N sizeM p g b),?_⟩
  rw [Nat.cast_zero]
  unfold NameBoard.budget
  positivity

end QIso.BatchAll

