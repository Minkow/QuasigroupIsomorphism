import Quasigroup.FibreDriveNext

/-! On a failed quotient skip the fine problem. Otherwise the first answer fixes both the fine representative and the subgroup passed to the second call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreDrive
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
variable (s : C.Split) (l : BatchProbe.Lift s)
variable (pos : 1 < C.activeSize) (proper : ¬ entire C.K) (u : Log s.top true)

theorem order : Nat.card s.Q ≤ Nat.card C.H :=
  Nat.card_le_card_of_surjective _ s.L.onto

def noTop (e : u.state = none) : Log C true where
  nodes := u.nodes+1
  state := none
  run := .noTop s pos proper (by have h := u.run; rw [e] at h; exact h)
  calls := u.calls
  count := u.count.trans (Nat.le_succ _)
  paid N x y := u.paid N x ((order s).trans y)

variable (z : s.Q) (L : List s.Q) (e : u.state = some (z,L))

include e in
theorem lifted : s.top.Run true u.nodes (.yes (s.q (l.pick z)) {x | x ∈ L}) := by
  have h := u.run
  rw [e] at h
  rw [l.valid]
  exact h

include e in
theorem works : s.top.ok (s.q (l.pick z)) :=
  Reply.contains (lifted s l u z L e).correct

include e in
theorem group : groupOf L = s.L.result C.B := by
  have h := u.run
  rw [e] at h
  exact Call.Run.source h

def fineInput := bottom t s l L (group s u z L e) (l.pick z) (works s l u z L e)

def both (v : Log (s.bottom (l.pick z) (works s l u z L e)) true) : Log C true where
  nodes := u.nodes+v.nodes+1
  state := send (s.L.preimage C.B).subtype (l.pick z) v.state
  run := by
    rw [reply_send]
    exact .both s pos proper _ _ _ (lifted s l u z L e) v.run
  calls := u.calls ++ v.calls
  count := by
    rw [List.length_append]
    exact (Nat.add_le_add u.count v.count).trans (Nat.le_succ _)
  paid N x y := by
    have a : Nat.card (s.L.result C.B) ≤ Nat.card s.Q :=
      Nat.card_le_card_of_injective _ (s.L.result C.B).subtype_injective
    have b : Nat.card (s.L.preimage C.B) ≤ Nat.card C.H :=
      Nat.card_le_card_of_injective _ (s.L.preimage C.B).subtype_injective
    rw [List.sum_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (u.paid N x ((order s).trans y))
      (v.paid N (a.trans ((order s).trans y)) (b.trans y))

end QIso.FibreDrive

