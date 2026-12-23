import Quasigroup.FibreDrivePull

/-! Phase-sensitive replies retain generator lists throughout the recursion. The log records reconstruction scans separately from the internal work of a projected comparison. -/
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

def send {G H : Type*} [Group G] [Group H] (f : G →* H) (r : H) : State G → State H
  | none => none
  | some (g,L) => some (r*f g,L.map f)

theorem reply_send {G H : Type*} [Group G] [Group H] (f : G →* H) (r : H) (q : State G) :
    reply (send f r q) = (reply q).send f r := by
  rcases q with _ | ⟨g,L⟩
  · rfl
  change Reply.yes _ {x | x ∈ L.map f} = Reply.yes _ (f '' {x | x ∈ L})
  rw [images]

structure Log (C : Call V a b O) (phase : Bool) where
  nodes : ℕ
  state : State C.H
  run : C.Run phase nodes (reply state)
  calls : List ℕ
  count : calls.length ≤ nodes
  paid : ∀ N : ℕ, Nat.card C.G ≤ N → Nat.card C.H ≤ N →
    calls.sum ≤ calls.length * (Nat.log2 N+2)

def fee {i : Mode} (u : Result C i) : ℕ :=
  match i, u.state with
  | .unary, some (_,L) => L.length+2
  | _, _ => 0

theorem fee_le {i : Mode} (u : Result C i) (N : ℕ) (h : Nat.card C.G ≤ N) :
    fee u ≤ Nat.log2 N+2 := by
  have d := lt_of_le_of_lt (u.compact.trans h) (Nat.lt_log2_self (n := N))
  have f := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp d
  have w : FibreLift.width u.state ≤ Nat.log2 N := by omega
  cases i with
  | base => exact Nat.zero_le _
  | unary =>
    cases e : u.state with
    | none => simp [fee,e]
    | some p =>
      obtain ⟨g,L⟩ := p
      rw [e] at w
      simp only [fee,e]
      exact Nat.add_le_add_right w _

end QIso.FibreDrive

