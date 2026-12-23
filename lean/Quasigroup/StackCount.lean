import Quasigroup.StackRunner

/-! One extra bit pays for the parent at every nonterminal step. This bounds all nodes even on arbitrarily truncated runs. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

variable {D : Script X Y} {w : X → ℝ} {rel : Y → Z → Prop} {good : X → Z → Prop}
  {x : X} {n k : ℕ}

theorem nodes_fork {m : ℕ} (pos : 0 < m) (t : Fin m → Search Y)
    (d : ℝ) (r : Fin m → ℝ) (p : ∀ i, 0 ≤ r i)
    (cost : ∀ i, r i + Real.logb 2 m + 1 ≤ d)
    (ok : ∀ i, ((t i).nodes : ℝ) ≤ 2 ^ r i) :
    ((Search.split m t).nodes : ℝ) ≤ (2:ℝ)^d := by
  let i : Fin m := ⟨0,pos⟩
  have one : (1 : ℝ) ≤ (2:ℝ)^(d-1) :=
    Real.one_le_rpow (by norm_num) (by linarith [cost i,p i,log_pos pos])
  have sum : (∑ j, ((t j).nodes : ℝ)) ≤ (2:ℝ)^(d-1) := by
    calc
      _ ≤ ∑ _j : Fin m, (2:ℝ)^(d-1-Real.logb 2 m) :=
        sum_le_sum fun j _ => (ok j).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [cost j]))
      _ = m * (2:ℝ)^(d-1-Real.logb 2 m) := by simp
      _ = _ := by
        have u := Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
          (show 0 < (m:ℝ) by exact_mod_cast pos)
        calc
          _ = 2^(Real.logb 2 m) * (2:ℝ)^(d-1-Real.logb 2 m) := by rw [u]
          _ = (2:ℝ)^(d-1) := by
            rw [← Real.rpow_add (by norm_num),add_sub_cancel]
  rw [Search.nodes,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  have b := Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (d-1)
  rw [sub_add_cancel] at b
  linarith

theorem Sized.nodes (s : Sized D w) (n : ℕ) (x : X) :
    ((run D n x).nodes : ℝ) ≤ (2:ℝ)^(w x) := by
  have f : (1 : ℝ) ≤ 2^(w x) := Real.one_le_rpow (by norm_num) (s.nonneg x)
  induction n generalizing x with
  | zero => simpa [run,Search.nodes] using f
  | succ n ih =>
    have p := s.falls x
    rw [run]
    cases u : D x with
    | stop t => simpa [Instruction.expand,Search.nodes] using f
    | fork k a c =>
      rw [u,Instruction.decreases] at p
      exact nodes_fork a _ _ (fun i => w (c i)) (fun i => s.nonneg _) p
        (fun i => ih (c i) (Real.one_le_rpow (by norm_num) (s.nonneg _)))


end QIso.Stack

