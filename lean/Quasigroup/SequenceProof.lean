import Quasigroup.PartialTransport

/-! The restrictions from earlier children must be retained.
In particular, the action on later children may split further. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue
variable [DecidableEq X] {β n : ℕ} {P : X → G → Prop} {f : Routine G X}
    {S : List G} {U : List X}

def combined (P : X → G → Prop) (L : List (List X)) (g : G) :=
  ∀ V ∈ L, Matches P V g

def mass (β : ℕ) (L : List (List X)) := (L.map (fun V => V.toFinset.card^(β+1))).sum

theorem mass_cons (V : List X) (L : List (List X)) :
    mass β (V::L) = V.toFinset.card^(β+1) + mass β L := by simp [mass]

structure SeqResult (P : X → G → Prop) (β n : ℕ) (s : State G)
    (L : List (List X)) (a : Outcome G) : Prop where
  correct : (reply a.state).Correct (fun g => (reply s).denotes g ∧ combined P L g)
  nodes : a.nodes ≤ n * mass β L
  leaves : a.leaves ≤ mass β L

variable (work : Works P β n f)
include work

theorem sequence_result (sol : Bound S X β n) (u : G) {s : State G}
    (inside : ∀ g, (reply s).denotes g → g ∈ coset u (groupOf S))
    (L : List (List X)) (parts : ∀ V ∈ L, Invariant S V.toFinset ∧ alive V n) :
    SeqResult P β n s L (sequence f s L) := by
  induction L generalizing s with
  | nil =>
    rw [sequence]
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    exact fun _ => ⟨fun h => h.1,fun h => ⟨h,fun _ m => False.elim (List.not_mem_nil m)⟩⟩
  | cons V L ih =>
    match s with
    | none =>
      refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
      exact fun _ => ⟨fun h => h.1,fun h => False.elim h⟩
    | some (r,T) =>
      have le : groupOf T ≤ groupOf S := narrow inside
      obtain ⟨m,a⟩ := parts V (.head _)
      have inv : Invariant T V.toFinset := fun g hg => m g (le hg)
      have good := work.result r T V inv (sol.restrict le) a
      have t := ih (s := (f r T V).state) (fun g h => inside g ((good g).mpr h).1)
        (fun W hw => parts W (.tail _ hw))
      refine ⟨?_,?_,?_⟩
      · intro g
        change (_ ∧ combined P (V::L) g) ↔ (reply (sequence f (f r T V).state L).state).denotes g
        rw [←t.correct]
        constructor
        · rintro ⟨w,k⟩
          exact ⟨(good g).mp ⟨w,k V (.head _)⟩,fun Y hy => k Y (.tail _ hy)⟩
        rintro ⟨w,k⟩
        have h := (good g).mpr w
        refine ⟨h.1,fun Y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl|hy
        · exact h.2
        exact k Y hy
      · rw [mass_cons,Nat.mul_add]
        exact Nat.add_le_add (work.nodes r T V inv (sol.restrict le) a) t.nodes
      rw [mass_cons]
      exact Nat.add_le_add (work.leaves r T V inv (sol.restrict le) a) t.leaves

theorem economical_result {member : G → List G → Bool}
    (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s) :
    Works P β n (economical member f) := by
  have change (S : List G) (V : List X) (inv : Invariant S V.toFinset) (sol : Bound S X β n) :
      Invariant (select member S) V.toFinset ∧ Bound (select member S) X β n :=
    ⟨fun g hg => inv g ((Short.generates ok _).le hg),sol.restrict (Short.generates ok _).le⟩
  constructor
  · intro u S V inv sol a g
    obtain ⟨m,h⟩ := change S V inv sol
    rw [economical,shrink_eq ok,← work.result u _ V m h a]
    unfold GoalAt
    rw [Short.generates ok]
  · intro u S V inv sol a
    obtain ⟨m,h⟩ := change S V inv sol
    exact work.nodes _ _ _ m h a
  intro u S V inv sol a
  obtain ⟨m,h⟩ := change S V inv sol
  exact work.leaves _ _ _ m h a

end QIso.Soluble
