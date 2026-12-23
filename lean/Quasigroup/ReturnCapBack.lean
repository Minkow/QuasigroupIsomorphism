import Quasigroup.ReturnCapLayer
import Quasigroup.AfterGraph

/-! Restrict a coordinate key to the subgroup returned by the coarse graph problem. The same cap applies after discarding inactive rows. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

variable {N : Subgroup G} {A : Type t} [AddCommGroup A] {P : Action G I A R}
    {K : Type l} {D : K → Type*} [∀ k, AddCommGroup (D k)] {φ : ∀ k, R →+ D k}
    (d : P.Layer N) (seen : Reads X (fun g : N => P.offset g.val))

variable {Z : Type*} {a c : Pattern I R Z} {u : G} {S : List G}
    (h : P.CoarseAnswer φ a c u S)
include h d seen

omit d [Finite X] in
theorem shrink : Reads X (fun n : N.subgroupOf (groupOf S) => h.live.offset n.val) := by
  intro i
  obtain ⟨key,e⟩ := seen i.val
  let up := fun g : N.subgroupOf (groupOf S) => (⟨g.val.val,g.property⟩ : N)
  exact ⟨fun g => key (up g),fun y z t => e (up y) (up z) t⟩

theorem back [N.Normal] [DecidableEq R] [Fintype K] (bound : Nat.card X ≤ b)
    {L : List a.Open} (all : ∀ i, i ∈ L) {T : List N} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Split φ) (s : State (groupOf S))
    (ex : (reply s).Correct (h.live.System a.times (P.target a c u) φ)) :
    (reply (h.back d L b T member s)).Correct (P.Exact a c) :=
  h.ambient (repair (h.layer d) (shrink seen h) bound all (inSub_all (h.below d) T gen)
    (Sims.member_subtype ok (groupOf S)) split a.times (P.target a c u) s ex)

end QIso.ReturnCap

