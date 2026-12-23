import Quasigroup.TallyGuides
import Quasigroup.SweepMeasured

/-! The single-point entry is obtained from the same measured computation as the other extensions. The initial parameter group is trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Short Schreier
variable (P Q : Table α) (x y : α)

omit [Fintype α] in
theorem singleton : (Sweep.start x y).Good PUnit.{u+1} := by
  have b : groupOf ([] : List (Perm α)) = ⊥ := by simp [groupOf]
  constructor
  · intro g h i j _
    change (1 : Perm α)⁻¹*g ∈ groupOf [] at i
    change (1 : Perm α)⁻¹*h ∈ groupOf [] at j
    simp only [b,Subgroup.mem_bot,inv_one,one_mul] at i j
    exact i.trans j.symm
  intro r L h
  change some ((1 : Perm α),[]) = some (r,L) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [b]
  exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩

def rootTrace := (Sweep.start x y).measured (initial_set P x).symm (Ink.point x y) (first Q y)

theorem rootTrace_eq : (rootTrace P Q x y).value = bootState P Q x y :=
  Run.measured_eq _ _ _ _

def rootSheet :=
  (firstTask P Q x y).install (rootTrace P Q x y).value (by
    rw [rootTrace_eq]
    exact bootState_ok P Q x y)

theorem rootSheet_eq : rootSheet P Q x y = (View.seed P Q x y).sheet := by
  unfold rootSheet
  simp only [rootTrace_eq]
  rfl

def seed : Item (initial P x) Q :=
  ⟨copy (View.seed P Q x y) (rootSheet P Q x y) (rootSheet_eq P Q x y),
    (rootTrace P Q x y).tries,(rootTrace P Q x y).log,0⟩

theorem seed_eq : (seed P Q x y).value = View.seed P Q x y :=
  copy_eq _ _ (rootSheet_eq P Q x y)

end QIso.Follow.Tally

