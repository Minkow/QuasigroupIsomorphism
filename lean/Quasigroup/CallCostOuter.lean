import Quasigroup.CallCostMixed
import Quasigroup.PrimeCut

/-! Account for each representative of the first restriction. Each branch invokes the supplied solver with the common restricted patch and its own reset target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable {H J : Subgroup G} {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (bound : H.index ≤ n) {solve : Solver H M} (d : Audit solve b)

def prices (q : Split H J n) (P : Patch J M) (w : M) :=
  q.reps.map fun t => (d.read q.keys (q.restricted P) (P.reset t w)).2.val

theorem paid (q : Split H J n) (P : Patch J M) (w : M) :
    (prices d q P w).sum ≤ n*b := by
  have k (L : List J) :
      (L.map fun t => (d.read q.keys (q.restricted P) (P.reset t w)).2.val).sum ≤ L.length*b := by
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*b)]
      exact Nat.add_le_add (Nat.le_of_lt_succ (Fin.isLt _)) ih
  exact (k q.reps).trans (Nat.mul_le_mul_right _ q.few)

theorem branch_value (q : Split H J n) (P : Patch J M) (w : M) (t : J) :
    q.branch P w solve t = Records.shift t (Sims.push q.back
      (d.read q.keys (q.restricted P) (P.reset t w)).1.val) := by
  exact congrArg (fun s => q.branch P w s t) d.same.symm

def firstCut : Audit (afterCut hit ok bound solve) (n*b) := by
  refine ⟨fun S P w => ?_,?_⟩
  · let q := partition H (internal S) hit ok bound (internal_all S)
    exact (afterCut hit ok bound solve S P w,⟨(prices d q P w).sum,Nat.lt_succ_of_le (paid d q P w)⟩)
  rfl

end QIso.CallCost

