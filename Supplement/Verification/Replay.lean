import Supplement.Verification.Reader
import Supplement.Trace.Script
import Quasigroup.StackVisits

/-!
# Replaying an annotated script

The reader charges the reports of the instructions it visits, the tests
at the terminals it reaches and one comparison per attempted bit. The
full traversal bounds every stream, including truncated inputs.
-/
set_option autoImplicit false
namespace QIso.Supplement.Verification
open Stack Trace
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}

abbrev Visit (X : Type u) (Y : Type v) := X → Instruction X Y × ℕ
abbrev Test (Y : Type v) := Y → Bool × ℕ

def close (T : Test Y) : Option Y → Meter
  | none => scan [false,false]
  | some y =>
    let b := T y
    pay b.2 (if b.1 then scan [false,true] else halt)

theorem tracks_close (T : Test Y) (o : Option Y) :
    Tracks (close T o) (terminal (Prod.fst ∘ T) o)
      ((o.toList.map (Prod.snd ∘ T)).sum + 2) := by
  cases o with
  | none => exact tracks_scan [false,false]
  | some y =>
    cases h : (T y).1
    · simp only [close,terminal,Option.all_some,Function.comp_apply,h,
        Bool.false_eq_true,if_false,Option.toList_some,List.map_singleton,
        List.sum_singleton]
      refine ⟨fun _ => rfl,fun _ => ?_,?_⟩
      · exact Nat.add_le_add_left (Nat.zero_le 2) _
      intro _ _ e
      contradiction
    · simp only [close,terminal,Option.all_some,Function.comp_apply,h,if_true,
        Option.toList_some,List.map_singleton,List.sum_singleton]
      exact (tracks_scan [false,true]).pay _

variable (D : Visit X Y) (T : Test Y)

def program : Script X Y := Prod.fst ∘ D

def walk : ℕ → X → Meter
  | 0,_ => halt
  | n+1,x =>
    let step := D x
    pay step.2 (match step.1 with
    | .stop s => close T s
    | .fork k _ c => compose (scan (fork k)) (many (fun i => walk n (c i)) (List.finRange k)))

def charge (n : ℕ) (x : X) :=
  ((visits (program D) n x).map (Prod.snd ∘ D)).sum +
    ((collect (run (program D) n x)).map (Prod.snd ∘ T)).sum +
    (code (program D) n x).length

private theorem add_children (v : I → List X) (r : I → List Y) (p : I → Bits) (l : List I) :
    ((l.flatMap v).map (Prod.snd ∘ D)).sum +
      ((l.flatMap r).map (Prod.snd ∘ T)).sum + (l.flatMap p).length =
      (l.map fun i => ((v i).map (Prod.snd ∘ D)).sum +
        ((r i).map (Prod.snd ∘ T)).sum + (p i).length).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      List.length_append]
    omega

theorem tracks_walk (n : ℕ) (x : X) :
    Tracks (walk D T n x) (replay (program D) (Prod.fst ∘ T) n x) (charge D T n x) := by
  induction n generalizing x with
  | zero => exact tracks_halt
  | succ n ih =>
    rw [walk,replay,charge,visits,run,code]
    change Tracks (pay (D x).2 (match program D x with
      | .stop s => close T s
      | .fork k _ c => compose (scan (fork k))
          (many (fun i => walk D T n (c i)) (List.finRange k)))) _ _
    cases e : program D x with
    | stop a =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Function.comp_apply,Instruction.expand,collect,List.length_cons,List.length_nil]
      rw [Nat.add_assoc]
      exact (tracks_close T a).pay _
    | fork k a c =>
      have z := ((tracks_scan (fork k)).compose
        (tracks_many (fun i => ih (c i)) (List.finRange k))).pay (D x).2
      unfold charge at z
      rw [←add_children] at z
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,Instruction.expand,collect,
        List.length_append]
      convert z using 1
      omega

end QIso.Supplement.Verification
