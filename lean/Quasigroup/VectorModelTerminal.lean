import Quasigroup.VectorModelBoard
import Quasigroup.ScalarOrbitGoal

/-! An executable endpoint for testing or small-index instances. The search stops when the source orbit closes. No enumeration of group elements is used. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

open Short Glue Schreier
namespace Stage
variable (A : Stage G) {N : Subgroup G} {m : ℕ} (fix : A.board.Fixed N)
    (width : Small ⊤ N m)

def equal (f : A.board.X → ℕ) (g : G) :=
  A.order.entries.all fun x => decide (A.board.source x = f (g • x))

theorem equal_iff (f : A.board.X → ℕ) (g : G) :
    A.equal f g = true ↔ ∀ x, A.board.source x = f (g • x) := by
  simp only [equal,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x => h x (A.order.all x),fun h x _ => h x⟩

def query (m : ℕ) : Query G := ⟨A.equal A.board.source,A.equal A.board.target,m⟩

include fix width in
theorem legal : Link (initial ⊤) (ScalarOrbit.goal G A.board.source A.board.target) (A.query m) := by
  refine ⟨fun _ _ => Subgroup.mem_top _,le_top,A.equal_iff _,A.equal_iff _,?_⟩
  intro L h t
  apply width L h
  exact t.imp fun {_ _} neq a => neq (fun x => congrArg A.board.source (fix _ a x).symm)

def terminal : Schreier.Filter A.board.Match where
  tests := [A.query m]
  works := fun ok s g => (A.legal fix width).restricted ok s (fun _ _ => Subgroup.mem_top _) g

def finish {T : List G} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) :
    A.board.Answer :=
  let F := A.terminal fix width
  ⟨Schreier.run member (start (select member T)) F.tests,
    F.answer ok ((Short.generates ok T).trans gen)⟩

end Stage

end QIso.VectorModel

