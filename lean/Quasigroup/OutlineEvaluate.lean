import Quasigroup.OutlineSend
import Quasigroup.FollowRepack

/-! The only nontrivial choice in the comparison step after the preliminary data is a derivation of the inner algorithm. The proof of equivalence supplies no representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
variable (inc : H.S ⊆ H'.S) (tag : Ink δ) (w : Request H'.S)
variable [Finite V] {k l : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
  (limit : Fintype.card α ≤ 2^l)

def execute : Option (a.Trace t o tag w small limit) :=
  if u : Nonempty (Plan A B (a.gate t o)) then
    some (Classical.choice ((Classical.choice u).run (tags o tag w) a.i t.i small limit))
  else none

def issue : Reply (Perm δ) :=
  ((a.execute t o tag w small limit).map (a.project t o tag w)).getD .no

def cost : ℕ :=
  ((a.execute t o tag w small limit).map (·.m)).getD 0

omit [Fintype δ] in
theorem charge : a.cost t o tag w small limit ≤ 3 + 6*(l*k*Fintype.card α) := by
  unfold cost
  cases a.execute t o tag w small limit with
  | none => exact Nat.zero_le _
  | some r => exact r.count

variable (h : a.Enforces t w)
include h in
theorem issue_ok :
    (a.issue t o tag w small limit).Correct (· ∈ (clipped H'.S K'.S
      (o.advance H' K' inc tag w).rule).accepts) := by
  unfold issue execute
  split
  · exact a.project_ok t o inc tag w h _
  next bad =>
    intro f
    exact ⟨fun v => Set.notMem_empty f
      ((a.early t o inc tag w h bad).subset v.1),False.elim⟩

def evaluate : Sheet H' K' :=
  (o.advance H' K' inc tag w).repack _ (a.issue_ok t o inc tag w small limit h)

theorem stored :
    (a.evaluate t o inc tag w small limit h).data.read.accepts =
      (o.advance H' K' inc tag w).rule.accepts :=
  Sweep.Problem.repack_eq _ _ _

theorem correct (f : Perm δ) :
    (a.evaluate t o inc tag w small limit h).permits f ↔
      (o.advance H' K' inc tag w).permits f := by
  rw [Sheet.permits,a.stored,Sweep.Problem.permits]
  rfl

end Place

end QIso.Outline

