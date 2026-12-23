import Quasigroup.SiftCost
import Quasigroup.SolubleRecords

/-! Membership from a faithful action on a separate, explicit set.
The position action is arbitrary and need not be faithful. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w z
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}
open Glue Soluble
variable {Y : Type w} [DecidableEq Y] [MulAction G Y] [Finite Y]
    (V : List Y) (b : ℕ) (size : Nat.card Y ≤ b) (base : Base (⊤ : Subgroup G) V)
include size base

omit [DecidableEq X] [MulAction G X] in
theorem compress [Finite G] (S : List G) :
    let T := select (member V b) S
    groupOf T = groupOf S ∧ 2^T.length ≤ Nat.card (groupOf S) := by
  have h := Short.generates (decides size base) S
  exact ⟨h,(short (decides size base) _).trans_eq (congrArg (fun H : Subgroup G => Nat.card H) h)⟩

theorem colors {C : Type z} [DecidableEq C] (c d : X → C)
    (r : G) (h : Records.Stable S U) :
    (reply (execute (colorAtom c d) (member V b) r S U).state).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ ∀ x ∈ U, c x = d (g • x)) :=
  Soluble.correct (colorAtom c d) (decides size base) (colors_local c d)
    (color_single c d) r (invariant h)

theorem tasks {atom : Atomic G X} {P : X → G → Prop} (task : Local P) (one : Single P atom)
    (r : G) (h : Records.Stable S U) :
    (reply (execute atom (member V b) r S U).state).Correct (GoalAt P r S U) :=
  Soluble.correct atom (decides size base) task one r (invariant h)

theorem records [Finite G] [Finite X] {m n L : ℕ}
    (cap : Nat.card X ≤ m) (room : Nat.card (groupOf S) < (L+1)^(n+1))
    (A B : List X) (r : G) :
    (reply (Records.solve (procedures (member V b) m X) A B L r S n).answer).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ Records.Maps A.toFinset B.toFinset g) :=
  Records.solved _ A B L r S
    (Soluble.exact (decides size base) _ _ (fun T x => Records.by_points _ T x cap)) n room

end QIso.Sims
