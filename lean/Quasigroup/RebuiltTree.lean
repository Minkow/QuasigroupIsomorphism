import Quasigroup.RebuiltDriver
import Quasigroup.SourcePlanVisit
import Quasigroup.FollowSize

/-! All nonempty leaves arise at completed source configurations. This bounds the uncompressed list entering the last sift, regardless of the terminal presentation. -/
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
variable (a : ℕ)

def tree := run (program law w b t x (SourcePlan.plan P b x).path) (fuel a n) .start

theorem issued {X : Vertex P Q s n c ε} {r : Answer α}
    (e : program law w b t x plan X = .stop (some r)) :
    ∃ (C : Config P) (V : View C Q) (a : C.Clear), r ∈ t.finish a V := by
  cases X with
  | start => simp only [program,Function.comp_apply,instrument] at e; contradiction
  | @live C h u V l f cert =>
    cases u with
    | done a =>
      simp only [program,Function.comp_apply,instrument,inspect,Instruction.stop.injEq] at e
      exact ⟨_,V,a,e⟩
    | more =>
      simp only [program,Function.comp_apply,instrument,inspect,next,branch] at e
      split at e <;> cases e

theorem leaf_length {r : Answer α} (e : r ∈ collect (tree law w b t x a)) :
    r.2.length ≤ (n.log2+1)*(n.log2+2) := by
  haveI : Nonempty α := ⟨x⟩
  obtain ⟨_,eq⟩ := producer ((collect_iff _ _).mp e)
  obtain ⟨C,V,u,k⟩ := issued law w b t x (SourcePlan.plan P b x).path eq
  exact local_length (V := V) (t.exact u V) (t.short u V) k
    (b.ambient.trans Nat.lt_log2_self.le)

theorem combined_length {r : Perm α} {L : List (Perm α)}
    (h : combine (tree law w b t x a) = some (r,L)) :
    L.length + 1 ≤ (tree law w b t x a).nodes * ((n.log2+1)*(n.log2+2)+1) :=
  (merged _ (fun _ h => leaf_length law w b t x a h) h).trans
    (Nat.mul_le_mul_right _ (collect_bound _ _ _))

end QIso.Rebuilt

