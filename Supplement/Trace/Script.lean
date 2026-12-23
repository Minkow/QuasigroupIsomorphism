import Supplement.Trace.Stream
import Quasigroup.StackRunner

/-!
# Binary records for a complete run of the outer script

A fork writes its positive arity in unary followed by a zero. A terminal
writes zero and a bit saying whether an unfiltered answer was issued.
The verifier reconstructs each instruction, uses its own child list and
reruns the terminal test. Exhausted fuel always fails the check.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Stack
universe u v
variable {X : Type u} {Y : Type v}

def fork (k : ℕ) : Bits := List.replicate k true ++ [false]

def code (D : Script X Y) : ℕ → X → Bits
  | 0,_ => []
  | t+1,x =>
    match D x with
    | .stop s => [false,s.isSome]
    | .fork k _ c => fork k ++ (List.finRange k).flatMap fun i => code D t (c i)

def terminal (test : Y → Bool) (s : Option Y) : Reader :=
  if s.all test then token [false,s.isSome] else fun _ => none

def replay (D : Script X Y) (test : Y → Bool) : ℕ → X → Reader
  | 0,_ => fun _ => none
  | t+1,x =>
    match D x with
    | .stop s => terminal test s
    | .fork k _ c => chain (token (fork k))
        (sequence (fun i => replay D test t (c i)) (List.finRange k))

theorem terminal_reads (test : Y → Bool) (s : Option Y) :
    Reads (terminal test s) [false,s.isSome] (∀ y ∈ s.toList, test y = true) := by
  have eq : s.all test = true ↔ ∀ y ∈ s.toList, test y = true := by
    cases s <;> simp
  unfold terminal
  split
  · rename_i h
    exact (token_reads _).iff (iff_of_true trivial (eq.mp h))
  · rename_i h
    intro a b
    exact iff_of_false (by simp) fun u => h (eq.mpr u.2)

theorem children_iff {k : ℕ} (f : Fin k → Search Y) (test : Y → Bool) :
    (∀ i ∈ List.finRange k, ∀ y ∈ collect (f i), test y = true) ↔
      ∀ y ∈ collect (.split k f), test y = true := by
  simp only [collect,List.mem_flatMap,List.mem_finRange,true_implies,true_and]
  constructor
  · rintro h y ⟨i,u⟩
    exact h i y u
  exact fun h i y u => h y ⟨i,u⟩

theorem replay_reads {D : Script X Y} {w : X → ℝ} (s : Sized D w)
    (test : Y → Bool) {x : X} {n : ℕ} (big : w x < n) :
    Reads (replay D test n x) (code D n x)
      (∀ y ∈ collect (run D n x), test y = true) := by
  induction n generalizing x with
  | zero => exact (not_lt.mpr (s.nonneg x) (by simpa using big)).elim
  | succ n ih =>
    have p := s.falls x
    rw [code,replay,run]
    cases e : D x with
    | stop a => exact terminal_reads test a
    | fork k a c =>
      rw [e,Instruction.decreases] at p
      rw [Nat.cast_succ] at big
      have h (i : Fin k) := ih (x := c i) (by linarith [p i,log_pos a])
      exact ((sequence_reads h (List.finRange k)).prefix (fork k)).iff (children_iff _ test)

end QIso.Supplement.Trace
