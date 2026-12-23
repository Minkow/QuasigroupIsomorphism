import Quasigroup.SweepBilling

/-! Convert the measured states to stored answers through exactly the same deletion procedure as the unlogged computation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {J : Type t} [Group J] {n : ℕ}

def Trace.next (d : Trace α X) (f : X → Trace α Y) : Trace α Y :=
  let v := f d.value
  ⟨v.value,d.tries + v.tries,d.log ++ v.log⟩

namespace Problem

def issue (z : Problem H K) (d : Trace α (State (Perm α))) (ok : z.Exact d.value) :
    Trace α (Sheet H K) := ⟨z.install _ ok,d.tries,d.log⟩

theorem issue_eq (z : Problem H K) (d : Trace α (State (Perm α))) (ok : z.Exact d.value)
    {w : State (Perm α)} (h : z.Exact w) (e : d.value = w) :
    (z.issue d ok).value = z.install w h := by subst w; rfl

variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

def charged := (extending o (inc x u) K' a).issue (bill o x u K' a)
  (by rw [bill_eq]; exact choices_exact _ _ _ _ _)

theorem charged_eq : (charged o x u K' a).value = single o x u K' a :=
  issue_eq _ _ _ _ (bill_eq _ _ _ _ _)

variable (e : H.S = H'.S)

def repeated := (extending o (H' := H') (le_of_eq e) K' a).issue (inspect o K' a)
  (by rw [inspect_eq]; exact renew_exact _ _ _ e)

theorem repeated_eq : (repeated o K' a e).value = unchanged o K' a e :=
  issue_eq _ _ _ _ (inspect_eq _ _ _)

end Problem

end QIso.Sweep

