import Quasigroup.CallCostBranch
import Quasigroup.AxisProductTally

/-! Record the mixed solver charges for precisely the layers and representatives visited by the unmodified cut solver. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open AxisProduct
open Gluing Tensor AxisSteps Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [Finite G] [Finite V] {A : Subgroup G} {b : ℕ}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 8200


open Calls
variable (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)
    {q : ℕ} {J : Subgroup G} (U : Split A J q) (P : Patch J V) (w : V)

def costs (t : J) : List ℕ :=
  (branch ok C (@s) U.keys (U.restricted P) (P.reset t w)).charges

def allCosts := U.reps.flatMap (costs ok C (@s) U P w)

theorem shape (t : J) :
    let d := branch ok C (@s) U.keys (U.restricted P) (P.reset t w)
    U.branch P w (localSolver ok C (layers (@s))) t =
      Records.shift t (Sims.push U.back d.result.state) ∧
    (costs ok C (@s) U P w t).length = weight ok C (layers (@s)) U P w t := by
  intro d
  refine ⟨?_,?_⟩
  · dsimp only [d]
    rw [branch_result]
    exact (accounting ok C (layers (@s)) U P w t).1
  exact d.length.trans (congrArg Calls.Result.calls (branch_result ok C (@s) _ _ _))

theorem same_count :
    (allCosts ok C (@s) U P w).length = total ok C (layers (@s)) U P w := by
  rw [allCosts,List.length_flatMap,total]
  congr 1
  exact List.map_congr_left fun t _ => (shape ok C (@s) U P w t).2

theorem bounded (z : ℕ) (m : z ∈ allCosts ok C (@s) U P w) : z ≤ b := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp m
  exact (branch ok C (@s) U.keys (U.restricted P) (P.reset t w)).each _ h

theorem inner :
    (allCosts ok C (@s) U P w).sum ≤ total ok C (layers (@s)) U P w * b := by
  rw [←same_count]
  have k (L : List ℕ) (h : ∀ z ∈ L, z ≤ b) : L.sum ≤ L.length * b := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*b)]
      exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun _ e => h _ (List.mem_cons_of_mem _ e))
  exact k _ (bounded ok C (@s) U P w)

theorem upper :
    (allCosts ok C (@s) U P w).sum ≤ q * (C.length * b) := by
  rw [←Nat.mul_assoc]
  exact (inner ok C (@s) U P w).trans
    (Nat.mul_le_mul_right _ (tally ok C (layers (@s)) U P w))

end QIso.CallCost

