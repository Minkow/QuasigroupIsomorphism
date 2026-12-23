import Quasigroup.RebuiltProgram

/-! Local exactness and the source potential bound combine to a correct search driver. Truth is established for the new program itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
open Stack
variable (t : Terminal P Q)
variable (x : α) (plan : Route n (tableZ n ε) (Agenda.initial P x))

theorem operates : Exact (program law w b t x plan) represents accepts := by
  intro X g
  cases X with
  | start =>
    change P.Iso Q g ↔ ∃ i : Fin (Fintype.card α),
      g ∈ (View.seed P Q x ((Fintype.equivFin α).symm i)).live
    rw [View.seed_union P Q x]
    exact Equiv.exists_congr (Fintype.equivFin α) (fun y => by rw [Equiv.symm_apply_apply])
  | @live C h r V l f cert =>
    cases r with
    | done a => exact t.exact a V g
    | @more C D k e q => exact next_exact law w b h e q V f cert g

theorem correct :
    Correct (program law w b t x plan) measure accepts .start (Stack.target P Q) :=
  ⟨legal law w b t x plan,rfl,operates law w b t x plan,fun _ => Iff.rfl⟩

end QIso.Rebuilt

