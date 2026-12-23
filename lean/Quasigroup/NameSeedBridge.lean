import Quasigroup.NameSeedInside

/-! Replace the plan-existence branch by a certified answer. The trace on the positive branch uses the returned plan. No earlier-failure branch enters the inner procedure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} [Add V] [Add W] [Finite V]
    {A : Profile P V} {B : Profile Q W}
    (a : Place A H H') (b : Place B K K') (o : Sheet H K) (inc : H.S ⊆ H'.S)
    (tag : Follow.Ink δ) (request : Request H'.S)
    {k l m : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
    (lim : Fintype.card α ≤ 2^l) (enf : a.Enforces b request)

def actual (d : Decision A B (a.gate b o) m n) : Option (a.Trace b o tag request small lim) :=
  match d with
  | .no _ => none
  | .yes u => some (inside small lim (Place.tags o tag request) a.i b.i u)

variable (d : Decision A B (a.gate b o) m n)

def answer : Reply (Perm δ) :=
  ((actual a b o tag request small lim d).map (a.project b o tag request)).getD .no

def nodes := ((actual a b o tag request small lim d).map (·.m)).getD 0

omit [Fintype δ] in
theorem bound : nodes a b o tag request small lim d ≤ 3+6*(l*k*Fintype.card α) := by
  unfold nodes
  cases actual a b o tag request small lim d with
  | none => exact Nat.zero_le _
  | some r => exact r.count

include enf in
theorem answer_ok :
    (answer a b o tag request small lim d).Correct (· ∈ (clipped H'.S K'.S
      (o.advance H' K' inc tag request).rule).accepts) := by
  cases d with
  | yes u =>
    exact a.project_ok b o inc tag request enf
      (inside small lim (Place.tags o tag request) a.i b.i u)
  | no bad =>
    intro f
    exact ⟨fun v => Set.notMem_empty f
      ((a.early b o inc tag request enf bad).subset v.1),False.elim⟩

def evaluate (enf : a.Enforces b request) : Sheet H' K' :=
  (o.advance H' K' inc tag request).repack _ (answer_ok a b o inc tag request small lim enf d)

theorem stored (enf : a.Enforces b request) :
    (evaluate a b o inc tag request small lim d enf).data.read.accepts =
      (o.advance H' K' inc tag request).rule.accepts :=
  Sweep.Problem.repack_eq _ _ _

end QIso.NameSeed

