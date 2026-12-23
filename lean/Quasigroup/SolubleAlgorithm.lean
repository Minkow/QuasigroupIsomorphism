import Quasigroup.DivisionWork

/-! Split under the generated group, visit the resulting classes
successively under the kernel, and merge all successful branches. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue
variable [DecidableEq X] {β n : ℕ} {P : X → G → Prop} {f : Routine G X}
    {S : List G} {U : List X}
abbrev Atomic (G : Type u) (X : Type v) := G → List G → X → State G

def Single (P : X → G → Prop) (atom : Atomic G X) :=
  ∀ u S x, (∀ g ∈ groupOf S, g • x = x) →
    (reply (atom u S x)).Correct (fun g => g ∈ coset u (groupOf S) ∧ P x g)

variable (atom : Atomic G X)

def simple (u : G) (S : List G) : List X → Outcome G
  | [] => idle (some (u,S))
  | x::_ => ⟨atom u S x,1,1⟩

def step (f : Routine G X) : Routine G X :=
  fun u S U => if 1 < U.toFinset.card then divide f u (plan S U) else simple atom u S U

def recurse (member : G → List G → Bool) : ℕ → Routine G X
  | 0 => fun u S _ => idle (shrink member (some (u,S)))
  | n+1 => economical member (step atom (recurse member n))

def execute (member : G → List G → Bool) : Routine G X :=
  fun u S U => recurse atom member U.toFinset.card u S U

theorem simple_correct (one : Single P atom) (u : G) (inv : Invariant S U.toFinset)
    (low : U.toFinset.card ≤ 1) :
    (reply (simple atom u S U).state).Correct (GoalAt P u S U) := by
  match U with
  | [] =>
    exact fun _ => ⟨fun h => h.1,fun m => ⟨m,fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  | x::t =>
    have eq (y : X) (h : y ∈ (x::t).toFinset) : y = x :=
      card_le_one.mp low y h x (List.mem_toFinset.mpr (.head _))
    have fixed (g : G) (hg : g ∈ groupOf S) : g • x = x :=
      eq _ (inv _ hg x (List.mem_toFinset.mpr (.head _)))
    intro g
    refine Iff.trans ?_ (one u S x fixed g)
    exact and_congr_right fun _ => ⟨fun h => h x (.head _),
      fun h y m => (eq y (List.mem_toFinset.mpr m)).symm ▸ h⟩

open Factors
variable (task : Local P) (one : Single P atom)
include task one

theorem next_step (work : Works P β n f) (u : G) (inv : Invariant S U.toFinset)
    (sol : Bound S X β (n+1)) (size : alive U (n+1)) :
    let a := step atom f u S U
    (reply a.state).Correct (GoalAt P u S U) ∧ a.nodes ≤ (n+1)*U.toFinset.card^(β+1) ∧
    a.leaves ≤ U.toFinset.card^(β+1) := by
  unfold step
  split
  · rename_i h
    have p := plan_sound sol size.2 inv h
    exact ⟨divide_correct work p sol size.2 u task inv,
      divide_nodes work p sol size.2 u size.1,divide_leaves work p sol size.2 u⟩
  rename_i low
  refine ⟨simple_correct atom one u inv (le_of_not_gt low),?_⟩
  have a := pow_pos size.1 (β+1)
  cases U with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons x t => exact ⟨Nat.mul_pos (Nat.succ_pos _) a,a⟩

theorem step_works (work : Works P β n f) : Works P β (n+1) (step atom f) :=
  ⟨fun u _ _ i s h => (next_step atom task one work u i s h).1,
    fun u _ _ i s h => (next_step atom task one work u i s h).2.1,
    fun u _ _ i s h => (next_step atom task one work u i s h).2.2⟩

end QIso.Soluble
