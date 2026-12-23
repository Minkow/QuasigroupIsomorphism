import Quasigroup.ReturnCapBack

/-! The exact answer on all rows from a coarse answer and any correct solver for the quotient systems. The program calls the solver once on a successful coarse answer. -/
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

variable {Z : Type*} {a c : Pattern I R Z}

def recover [N.Normal] [DecidableEq R] [Fintype K] (bound : Nat.card X ≤ b)
    {L : List a.Open} (all : ∀ i, i ∈ L) {T : List N} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Nonempty (Split φ)) (solver : P.Solver φ a c) (s : State G)
    (valid : (reply s).Correct (P.Coarse φ a c)) :
    {w : State G // (reply w).Correct (P.Exact a c)} :=
  match s with
  | none => ⟨none,Action.rejected valid⟩
  | some (u,Y) =>
    let h : P.CoarseAnswer φ a c u Y := ⟨valid⟩
    let z := solver h
    ⟨h.back d L b T member z.val,back d seen h bound all gen ok split.some z.val z.property⟩

end QIso.ReturnCap

