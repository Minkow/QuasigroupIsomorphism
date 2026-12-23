import Quasigroup.Information
import Mathlib.Tactic.Tauto

/-! Finite chain rules with a variable prefix, including the last-column
identity when the row total is known. -/
namespace QIso.Entropy.Law
open Finset
noncomputable section
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G] (μ : Law Ω)

def history (X : ℕ → Ω → G) (n : ℕ) (w : Ω) (j : ℕ) := if j < n then X j w else 0
def totalAt (X : ℕ → Ω → G) (n : ℕ) (w : Ω) := ∑ i ∈ range n, X i w
def observed (X : ℕ → Ω → G) (n i : ℕ) (w : Ω) :=
  (totalAt X n w,history X i w)

omit [Fintype Ω] in
theorem history_eq (X : ℕ → Ω → G) (n : ℕ) (x y : Ω) :
    history X n x = history X n y ↔ ∀ i < n, X i x = X i y := by
  constructor
  · intro h i hi
    simpa only [history,if_pos hi] using congrFun h i
  · intro h
    funext i
    unfold history
    split
    · exact h _ ‹_›
    · rfl

omit [Fintype Ω] in
theorem history_succ (X : ℕ → Ω → G) (n : ℕ) (x y : Ω) :
    history X (n+1) x = history X (n+1) y ↔ X n x = X n y ∧ history X n x = history X n y := by
  rw [history_eq,history_eq]
  exact ⟨fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩, by
    rintro ⟨h,hh⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · exact hh _ he
    · exact h⟩

theorem ent_history_zero (X : ℕ → Ω → G) : μ.ent (history X 0) = 0 := by
  rw [show history X 0 = fun _ => fun _ => 0 by funext _ i; simp [history]]
  exact μ.constant _

theorem history_le (X : ℕ → Ω → G) (n : ℕ) :
    μ.ent (history X n) ≤ ∑ i ∈ range n, μ.ent (X i) := by
  induction n with
  | zero => simp [ent_history_zero]
  | succ n ih =>
    have he : μ.ent (history X (n+1)) = μ.joint (X n) (history X n) :=
      μ.change fun x y => by rw [history_succ,Prod.mk.injEq]
    rw [he,sum_range_succ,add_comm]
    exact (μ.subadd _ _).trans (add_le_add le_rfl ih)

theorem chain (X : ℕ → Ω → G) (n t : ℕ) :
    (∑ i ∈ range t, μ.cond (X i) (observed X n i)) =
      μ.ent (observed X n t) - μ.ent (totalAt X n) := by
  induction t with
  | zero =>
    have he : μ.ent (observed X n 0) = μ.ent (totalAt X n) := by
      refine μ.change fun x y => ?_
      simp [observed,history_eq]
    rw [he,sub_self,range_zero,sum_empty]
  | succ t ih =>
    have he : μ.joint (X t) (observed X n t) = μ.ent (observed X n (t+1)) := by
      refine μ.change fun x y => ?_
      simp only [observed, Prod.mk.injEq, history_succ]
      tauto
    rw [sum_range_succ,ih,cond,he]
    ring

theorem last_column (X : ℕ → Ω → G) (t : ℕ) :
    (∑ i ∈ range t, μ.cond (X i) (observed X (t+1) i)) =
      μ.ent (history X (t+1)) - μ.ent (totalAt X (t+1)) := by
  rw [chain]
  congr 1
  refine μ.change fun x y => ?_
  simp only [observed, Prod.mk.injEq,history_succ,totalAt,sum_range_succ]
  constructor
  · rintro ⟨h,h'⟩
    have htot := sum_congr (s₁ := range t) rfl
      (fun i hi => (history_eq X t x y).mp h' i (mem_range.mp hi))
    rw [htot] at h
    exact ⟨add_left_cancel h,h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨congrArg₂ (·+·) (sum_congr rfl
      fun i hi => (history_eq X t x y).mp h' i (mem_range.mp hi)) h, h'⟩

end
end QIso.Entropy.Law
