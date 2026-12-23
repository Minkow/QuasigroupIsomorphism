import Quasigroup.SolubleAlgorithm

/-! A polynomial number of local calls for every soluble permutation
image. Only the two numerical literature inputs from the linear
estimate are needed for the exponent. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue
variable [DecidableEq X] {β n : ℕ} {P : X → G → Prop} {f : Routine G X}
    {S : List G} {U : List X}
variable (atom : Atomic G X)
variable {member : G → List G → Bool} (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
include ok

theorem compressed [Finite G] {u v : G} {T : List G}
    (h : (execute atom member u S U).state = some (v,T)) :
    2^T.length ≤ Nat.card G := by
  rw [execute] at h
  generalize U.toFinset.card = m at h
  cases m with
  | zero => exact short_reply ok (some (u,S)) h
  | succ n =>
    exact short_reply ok
      ((step atom (recurse atom member n) u (select member S) U).state) h

open Factors
variable (task : Local P) (one : Single P atom)
include task one

theorem recursive (n : ℕ) : Works P β n (recurse atom member n) := by
  induction n with
  | zero =>
    have t (U : List X) (h : alive U 0) : False := (not_le.mpr h.1) h.2
    exact ⟨fun _ _ _ _ _ h => (t _ h).elim,fun _ _ _ _ _ h => (t _ h).elim,
      fun _ _ _ _ _ h => (t _ h).elim⟩
  | succ n ih =>
    rw [recurse]
    exact economical_result (step_works atom task one ih) ok

theorem bounded (u : G) (inv : Invariant S U.toFinset) (sol : Bound S X β U.toFinset.card) :
    let r := execute atom member u S U
    (reply r.state).Correct (GoalAt P u S U) ∧
      r.nodes ≤ U.toFinset.card^(β+2) ∧ r.leaves ≤ U.toFinset.card^(β+1) := by
  cases U with
  | nil =>
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    intro g
    refine Iff.trans ?_ (shrink_eq ok (some (u,S)) g).symm
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ m => False.elim (List.not_mem_nil m)⟩⟩
  | cons x t =>
    have size : alive (x::t) (x::t).toFinset.card :=
      ⟨Finset.card_pos.mpr ⟨_,List.mem_toFinset.mpr (.head _)⟩,le_rfl⟩
    have q := recursive (β := β) atom ok task one (x::t).toFinset.card
    refine ⟨q.result u S _ inv sol size,?_,q.leaves u S _ inv sol size⟩
    rw [pow_succ' _ (β+1)]
    exact q.nodes u S _ inv sol size

theorem correct (u : G) (inv : Invariant S U.toFinset) :
    (reply (execute atom member u S U).state).Correct (GoalAt P u S U) :=
  (bounded atom ok task one u inv (always S X _)).1

theorem solve {a : ℝ} (order : PrimitivePrice.{v}) (linear : PrimitiveLinear.{v} a)
    (power : linearConstant a + 1 ≤ β) (u : G) (inv : Invariant S U.toFinset)
    (sol : SolubleOn S X) :
    let r := execute atom member u S U
    (reply r.state).Correct (GoalAt P u S U) ∧
      r.nodes ≤ U.toFinset.card^(β+2) ∧ r.leaves ≤ U.toFinset.card^(β+1) :=
  bounded atom ok task one u inv (polynomial order linear power sol _)

end QIso.Soluble
