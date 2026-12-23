import Supplement.Verification.Replay
import Supplement.Trace.Retain

/-!
# Keeping the same visits when terminal data are retained
-/
set_option autoImplicit false
namespace QIso.Supplement.Verification
open Stack Trace Colors
universe u v
variable {X : Type u} {Y : Type v}

def retained (D : Visit X Y) : Visit X (Leaf (program D)) :=
  fun x => let step := D x
           (retain (program D) x step.1 rfl,step.2)

private def descend {Z : Type v} (f : X → List X) (b : Instruction X Z) : List X :=
  match b with
  | .stop _ => []
  | .fork k _ c => (List.finRange k).flatMap fun i => f (c i)

theorem visits_retained (D : Script X Y) (n : ℕ) (x : X) :
    visits (tagged D) n x = visits D n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have step (b : Instruction X Y) (e : D x = b) :
        descend (visits (tagged D) n) (retain D x b e) = descend (visits D n) b := by
      cases b with
      | stop a => cases a <;> rfl
      | fork k a c => simp only [retain,descend,ih]
    exact congrArg (x :: ·) (step (D x) rfl)

def overhead (D : Visit X Y) (n : ℕ) (x : X) :=
  ((visits (program D) n x).map (Prod.snd ∘ D)).sum

theorem retained_charge (D : Visit X Y) (T : Test (Leaf (program D))) (n : ℕ) (x : X) :
    charge (retained D) T n x = overhead D n x +
      ((collect (run (tagged (program D)) n x)).map (Prod.snd ∘ T)).sum +
      (code (program D) n x).length := by
  rw [charge,show program (retained D) = tagged (program D) from rfl,
    visits_retained,retained_code]
  rfl

theorem bare_charge (D : Visit X Y) (n : ℕ) (x : X) :
    charge D (fun _ => (false,0)) n x = overhead D n x + (code (program D) n x).length := by
  have z (l : List Y) : (l.map (fun _ => (0:ℕ))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih]
  change overhead D n x + ((collect (run (program D) n x)).map (fun _ => (0:ℕ))).sum + _ = _
  rw [z,Nat.add_zero]

end QIso.Supplement.Verification
