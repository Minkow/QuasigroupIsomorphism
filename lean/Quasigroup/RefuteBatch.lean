import Quasigroup.RefuteVerify

/-! Certify every query in a prescribed list. Empty answers require an exact match of list lengths, so no role or pair of origins may be omitted. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable (P Q : Table (Fin n))

abbrev Query (n : ℕ) := Table (Fin n) × Table (Fin n)
abbrev Bundle := List (List ℕ)

def check : List (Query n) → Bundle → Bool
  | [],[] => true
  | q::l,t::v => verify q.1 q.2 t && check l v
  | _,_ => false

def pack (l : List (Query n)) : Bundle := l.map fun q => prove q.1 q.2

def No (l : List (Query n)) := ∀ q ∈ l, ¬∃ g, q.1.Iso q.2 g

theorem all_no {l : List (Query n)} {v : Bundle} (e : check l v = true) :
    No l ∧ l.length = v.length := by
  induction l generalizing v with
  | nil =>
    cases v
    · exact ⟨fun _ u => (List.not_mem_nil u).elim,rfl⟩
    contradiction
  | cons q l ih =>
    cases v with
    | nil => contradiction
    | cons t v =>
      rw [check,Bool.and_eq_true] at e
      obtain ⟨u,j⟩ := ih e.2
      refine ⟨?_,congrArg Nat.succ j⟩
      intro x h
      rcases List.mem_cons.mp h with rfl|m
      · exact valid _ _ e.1
      exact u _ m

theorem all_test (l : List (Query n)) : check l (pack l) = true ↔ No l := by
  refine ⟨fun e => (all_no e).1,?_⟩
  induction l with
  | nil => exact fun _ => rfl
  | cons q l ih =>
    intro u
    rw [pack,List.map_cons,check,Bool.and_eq_true]
    exact ⟨(self_test _ _).mpr (u q List.mem_cons_self),
      ih (fun x h => u x (List.mem_cons_of_mem _ h))⟩

end QIso.Refute

