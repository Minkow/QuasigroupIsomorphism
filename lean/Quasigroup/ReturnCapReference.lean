import Quasigroup.ReturnCapSmall
import Quasigroup.ReturnCapFilter

/-! The executable reference solver needs only an index bound and the original position count. Solving the quotient equation first keeps the interface open to a faster solver. -/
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

variable [DecidableEq R] [Fintype K] [N.Normal] {Z : Type*} {a c : Pattern I R Z}
    (bound : Nat.card X ≤ b) {L : List a.Open} (all : ∀ i, i ∈ L)
    {T : List N} (gen : groupOf T = ⊤) {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Nonempty (Split φ)) {m : ℕ} (width : Small ⊤ N m)

def tests {u : G} {Y : List G} (h : P.CoarseAnswer φ a c u Y) :
    Schreier.Filter (h.live.System a.times (P.target a c u) φ) :=
  let F := filter (h.layer d) (shrink seen h) bound all (inSub_all (h.below d) T gen)
    (Sims.member_subtype ok (groupOf Y)) (restrict width) a.times (P.target a c u)
  F.adapt (h.live.recombine a.times (P.target a c u) split.some)

def reference : P.Solver φ a c :=
  Action.fromTests member ok (fun h => tests d seen bound all gen ok split width h)

end QIso.ReturnCap

