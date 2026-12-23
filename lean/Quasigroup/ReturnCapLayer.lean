import Quasigroup.ReturnCapCorrection
import Quasigroup.CoarseReturn

/-! Repair the original equality with the smaller bound, using the same translations on the representative and on every homogeneous generator. -/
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

variable [N.Normal] [DecidableEq R] [Fintype K] (bound : Nat.card X ≤ b)
    {L : List I} (all : ∀ i, i ∈ L) {T : List N} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

include d seen bound all gen ok in
theorem repair (split : Split φ) (a c : I → R) (s : State G)
    (approx : (reply s).Correct (P.System a c φ)) :
    (reply (Repair.compute N (P.error a) L b T member (c-a) s)).Correct
      (fun g => P.move g a = c) := by
  letI := P.linearAll
  let U := P.allPatch a
  have eq : U.error = P.error a := P.value_all a
  have ad (n) (h : n ∈ N) (g : G) : P.error a (n*g) = P.error a n + P.error a g := by
    rw [←eq]
    exact d.quiet.add U (by rw [QuotientGroup.ker_mk']; exact h) g
  have u : Reads X (fun g : N => P.error a g.val) := by
    have e : (fun g : N => P.error a g.val) = fun g : N => P.offset g.val :=
      funext fun g => d.at_kernel g.property a
    rw [e]
    exact seen
  let f := Repair.search N (P.error a) L b T member
  have fix : U.Correction (QuotientGroup.mk' N).ker f := by
    rw [QuotientGroup.ker_mk']
    exact correction _ u bound all gen ok U eq ad
  have fine := d.quiet.restored U fix (c-a) s
    (fun g => (d.equation a c g).symm.trans ((P.recombine a c split g).symm.trans (approx g)))
  rw [eq] at fine
  intro g
  exact (show P.move g a = c ↔ P.error a g = c - a from sub_left_inj.symm).trans (fine g)

end QIso.ReturnCap

