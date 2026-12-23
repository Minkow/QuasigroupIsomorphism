import Quasigroup.AxisProductOnce
import Quasigroup.CutSolver

/-! Count the layer calls in the actual cut branches, including the early stops at empty answers. The number of cosets is not raised to the length of the original flag. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [Finite G] [Finite V] {A : Subgroup G}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 8200

open Calls
variable (C : Chain G (⊤ : AddSubgroup V)) (s : Restricted A V)
    {b : ℕ} {J : Subgroup G} (q : Split A J b) (P : Patch J V) (w : V)

def weight (t : J) :=
  (walk ok C (@s) q.keys (q.restricted P) (P.reset t w)).calls

def total := (q.reps.map (weight ok C (@s) q P w)).sum

theorem tally : total ok C (@s) q P w ≤ b*C.length := by
  have h (L : List J) : (L.map (weight ok C (@s) q P w)).sum ≤ L.length*C.length := by
    induction L with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (t.length*_)]
      exact Nat.add_le_add (walk ok C (@s) q.keys (q.restricted P) (P.reset x w)).upper ih
  exact (h q.reps).trans (Nat.mul_le_mul_right _ q.few)

theorem accounting (t : J) :
    let z := walk ok C (@s) q.keys (q.restricted P) (P.reset t w)
    q.branch P w (localSolver ok C (@s)) t = Records.shift t (Sims.push q.back z.state) ∧
      (z.state ≠ none → weight ok C (@s) q P w t = C.length) :=
  ⟨rfl,(walk ok C (@s) q.keys (q.restricted P) (P.reset t w)).full⟩

variable {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ A) (cost : A.index ≤ b)
    (S : List G) (Q : Patch (groupOf S) V)

def singleCut : Solver G V := afterCut hit ok cost (localSolver ok C (@s))

theorem sum_bound {N : ℕ} (n : C.length ≤ N) :
    let u := partition A (internal S) hit ok cost (internal_all S)
    total ok C (@s) u Q w ≤ b*N ∧
      (reply (singleCut ok C (@s) hit cost S Q w).val).Correct (fun g => Q.error g = w) :=
  ⟨(tally ok C (@s) _ Q w).trans (Nat.mul_le_mul_left _ n),
    (singleCut ok C (@s) hit cost S Q w).property.1⟩

end QIso.AxisProduct

