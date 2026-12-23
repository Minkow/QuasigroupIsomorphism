import Supplement.Verification.Replay
import Supplement.Verification.Account
import Supplement.AllOrders.Cost

/-!
# Verification below the threshold

The same candidate predicate as in the direct search precedes the two
tag comparisons. The unused compression allowance covers the final end
test, even on the carrier of size one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification
open Equiv Schreier AllOrders
variable {A : Type} [Fintype A] (F : Goal (Perm A)) (x : ℕ)

def single (g : Perm A) :
    Account (Trace.terminal (fun _ => false) (Direct.attempt F g)) where
  meter := pay (1+2*x) (close (fun _ => (false,0)) (Direct.attempt F g))
  bill := 1+2*x+2
  tracks := by
    apply Tracks.pay
    have a := tracks_close (fun _ : Perm A × List (Perm A) => (false,0)) (Direct.attempt F g)
    cases e : Direct.attempt F g with
    | none => rw [e] at a; exact a
    | some y => rw [e] at a; exact a

def direct : Account (Direct.read F) :=
  Account.menu (single F x) (Direct.choices A)

theorem direct_count {N : ℕ} (e : A ≃ Fin N) (l : ℕ) :
    (direct F x).count ≤ Direct.budget N l x := by
  have sum (v : List (Perm A)) : (v.map fun i => (single F x i).bill).sum =
      (1+2*x+2)*v.length := by
    induction v with
    | nil => simp
    | cons g t ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,add_comm]
      rfl
  change ((Direct.choices A).map fun i => (single F x i).bill).sum + 1 ≤ _
  rw [sum,Direct.choice_count e,add_mul,Direct.budget]
  have := Nat.factorial_pos N
  omega

end QIso.Supplement.Verification
