import Quasigroup.ReturnCapQuery

/-! Run the unmodified coordinate solver with a bound on the number of observable values. This changes no coset convention or multiplication order. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

variable [DecidableEq R] {N : Subgroup G} (err : G → I → R)
    (seen : Reads X (fun g : N => err g.val)) (bound : Nat.card X ≤ b)
    {L : List I} (all : ∀ i, i ∈ L) {T : List N} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
include seen bound all gen ok

theorem correction [DistribMulAction G (I → R)] (P : Patch G (I → R))
    (equal : P.error = err) (law : ∀ n ∈ N, ∀ g, err (n*g) = err n + err g) :
    P.Correction N (Repair.search N err L b T member) := by
  intro z
  change (reply _).Correct (fun g => g ∈ N ∧ P.error g = z)
  rw [equal]
  exact Sims.push_subtype _ (fun g => err g = z)
    (compute (fun x y => law _ x.property y.val) seen bound L all (Sims.member_subtype ok N) gen z)

end QIso.ReturnCap

