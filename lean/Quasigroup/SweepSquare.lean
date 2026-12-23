import Quasigroup.SweepMotion

/-! Rectangular comparison on a whole finite position set by an existing orbit and block recursion. The correctness proof is independent of any bound on the order of a primitive image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}

open Soluble
variable [MulAction G X] (R : X → Y → Prop) (e : X ≃ Y)

def atom (u : G) (S : List G) (x : X) :=
  if R x (e (u • x)) then some (u,S) else none

theorem leaf : Single (fun x (g : G) => R x (e (g • x))) (atom R e) := by
  intro r T x fix g
  have eq (m : g ∈ coset r (groupOf T)) : g • x = r • x := by
    obtain ⟨h,hg,rfl⟩ := mem_coset.mp m
    rw [mul_smul,fix _ hg]
  unfold atom
  split
  · rename_i ok
    exact ⟨fun t => t.1,fun m => ⟨m,by dsimp only; rwa [eq m]⟩⟩
  rename_i bad
  exact ⟨fun t => (bad (eq t.1 ▸ t.2)).elim,False.elim⟩

theorem local_rect (q : Square R) : Local (fun x (g : G) => R x (e (g • x))) := by
  intro x a b c h j k
  rw [smul_inv_smul] at j
  rw [mul_smul,mul_smul]
  exact q h j k

variable [Fintype X] (member : G → List G → Bool) (T : List G)

def task :=
  execute (atom R e) member 1 T univ.toList

theorem task_correct (q : Square R) (ok : ∀ g A, member g A = true ↔ g ∈ groupOf A)
    (gen : groupOf T = ⊤) :
    (reply (task R e member T).state).Correct (fun g => ∀ x, R x (e (g • x))) := by
  have inv : Invariant T (univ.toList (α := X)).toFinset := by
    intro g m x i
    simp
  intro g
  refine Iff.trans ?_ (correct (atom R e) ok (local_rect R e q) (leaf R e) 1 inv g)
  simp only [GoalAt,Matches,gen,mem_toList,mem_univ,forall_const]
  exact ⟨fun h => ⟨Subgroup.mem_top _,h⟩, fun h => h.2⟩

end QIso.Sweep

