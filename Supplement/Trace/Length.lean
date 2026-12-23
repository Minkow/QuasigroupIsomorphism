import Supplement.Trace.Script
import Quasigroup.StackVisits

/-!
# Exact record length

Each edge accounts for one unary digit in the parent's arity.
The other digits are one delimiter per vertex and one bit per leaf.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Stack Finset
universe u v
variable {X : Type u} {Y : Type v} {D : Script X Y} {w : X → ℝ}

theorem length_formula (s : Sized D w) {x : X} {n : ℕ} (big : w x < n) :
    (code D n x).length + 1 = 2*(run D n x).nodes + (run D n x).leaves := by
  induction n generalizing x with
  | zero => exact (not_lt.mpr (s.nonneg x) (by simpa using big)).elim
  | succ n ih =>
    have p := s.falls x
    rw [code,run]
    cases e : D x with
    | stop _ => rfl
    | fork k a c =>
      rw [e,Instruction.decreases] at p
      rw [Nat.cast_succ] at big
      have h (i : Fin k) := ih (x := c i) (by linarith [p i,log_pos a])
      have add := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
      rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum] at add
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at add
      simp only [fork,List.length_append,List.length_replicate,List.length_cons,
        List.length_nil,List.length_flatMap,Instruction.expand,Search.nodes,Search.leaves]
      rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
      omega

theorem leaves_le_nodes (t : Search Y) : t.leaves ≤ t.nodes := by
  induction t with
  | leaf => exact le_rfl
  | split k f ih =>
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => ih i).trans (Nat.le_add_left _ 1)

theorem length_bound (s : Sized D w) {x : X} {n : ℕ} (big : w x < n) :
    (code D n x).length + 1 ≤ 3*(run D n x).nodes := by
  rw [length_formula s big]
  have := leaves_le_nodes (run D n x)
  omega

end QIso.Supplement.Trace
