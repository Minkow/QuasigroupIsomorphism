import Quasigroup.SweepGuesses

/-! The instruction for one name performs one request on a redundant root and at most n rooted comparisons otherwise. The order and point data are shared by all the guesses. -/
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
variable {n : ℕ} {J : Type t} [Group J]
namespace Problem
variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

def inspect : Trace α (State (Perm α)) :=
  if K.S = K'.S then ⟨repaint o a,0,[Call.colors (Run.fromSheet o) a]⟩
  else ⟨none,0,[]⟩

theorem inspect_eq : (inspect o K' a).value = renew o K' a := by
  unfold inspect renew
  split <;> rfl

theorem inspect_cost : (inspect o K' a).tries = 0 ∧ (inspect o K' a).log.length ≤ 1 := by
  unfold inspect
  split <;> simp

theorem inspect_groups (b : (Run.fromSheet o).Good J) :
    ∀ c ∈ (inspect o K' a).log, Based J c.input := by
  unfold inspect
  split
  · intro c e
    obtain rfl := List.mem_singleton.mp e
    exact b.2
  exact fun _ e => (List.not_mem_nil e).elim

def bill : Trace α (State (Perm α)) :=
  if h : x ∈ H.S then inspect o K' a else guesses o x u K' a h

theorem bill_eq : (bill o x u K' a).value = choices o x u K' a := by
  unfold bill choices
  split
  · exact inspect_eq _ _ _
  exact guesses_eq _ _ _ _ _ _

theorem bill_cost (high : Fintype.card α ≤ n) :
    (bill o x u K' a).tries ≤ n ∧ (bill o x u K' a).log.length ≤ n*(n+2) := by
  unfold bill
  split
  · haveI : Nonempty α := ⟨x⟩
    have p := Fintype.card_pos.trans_le high
    obtain ⟨v,s⟩ := inspect_cost o K' a
    exact ⟨v.le.trans (Nat.zero_le _),s.trans (Nat.mul_pos p (by omega))⟩
  exact guessed _ _ _ _ _ _ high

theorem bill_groups (b : (Run.fromSheet o).Good J) :
    ∀ c ∈ (bill o x u K' a).log, Based J c.input := by
  unfold bill
  split
  · exact inspect_groups _ _ _ b
  exact guess_groups _ _ _ _ _ _ b

end Problem

end QIso.Sweep

