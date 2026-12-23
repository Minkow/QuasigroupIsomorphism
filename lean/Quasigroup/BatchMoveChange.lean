import Quasigroup.BatchAllPick

/-! Pull back both the target multiplication and its unary colors. No compatibility of the original tables with the chosen identification is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMove
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll

variable (M : Side α D) (N : Side β D) (e : α ≃ β)

def change : Side α D where
  tab := {
    mul := fun x y => e.symm (N.tab.mul (e x) (e y))
    left := fun x => e.symm.bijective.comp ((N.tab.left (e x)).comp e.bijective)
    right := fun y => e.symm.bijective.comp ((N.tab.right (e y)).comp e.bijective)
  }
  ink := N.ink ∘ e

theorem transfer : Global (change N e).tab N.tab (change N e).paint N.paint e :=
  ⟨fun _ _ => e.apply_symm_apply _,fun _ _ _ => rfl⟩

theorem local_iff (p : Perm α) (A : Set α) :
    Test M.tab (change N e).tab M.paint (change N e).paint p A ↔
      Test M.tab N.tab M.paint N.paint (p.trans e) A := by
  constructor
  · intro t
    exact t.trans (Test.localize (transfer N e) _)
  intro t
  exact (t.trans (Test.localize (transfer N e).symm _)).congr
    (fun x _ => e.symm_apply_apply (p x))

variable (U : Family.Base V G) (f : α → D) (g : G)

def original (P : Table α) (f : α → D) : Side α D := ⟨P,f⟩

theorem checked_iff (p : Perm α) :
    Checked U (original P f) (change N e) g p ↔
      U.comparisons N.tab (original P f).paint N.paint e g p :=
  and_congr Iff.rfl (forall_congr' (fun i => local_iff (original P f) N e p (part V i)))

theorem feasible_iff :
    all U (original P f) (change N e) g ↔
      U.feasible (original P f).paint N.tab N.paint e g := by
  apply forall_congr'
  intro i
  apply exists_congr
  intro p
  exact (and_iff_right rfl).trans (and_congr Iff.rfl (local_iff (original P f) N e p (part V i)))

end QIso.BatchMove

