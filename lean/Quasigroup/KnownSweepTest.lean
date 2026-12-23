import Quasigroup.KnownSweepCompare
import Quasigroup.KnownBoardChoose

/-! Handle an empty source immediately. For a live source solve one auxiliary problem per retained point generator. The subgroup they generate is sufficient for the comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
variable [Fintype α] [Fintype X] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (bs : Nat.card X ≤ (n+n^2)^2)
    (R : X → Y → Prop) (q : Square R)
set_option maxHeartbeats 2800000

def test {s : State (Perm α)} (F : Motion s X Y)
    (alloc : Allocation l n c ε s) : Output (wanted F R) n c ε :=
  match s,F,alloc with
  | none,_,_ =>
    ⟨none,0,fun _ => ⟨fun ⟨h,_⟩ => h,False.elim⟩,fun _ _ h => by contradiction,
      by rw [Nat.cast_zero]; unfold cost; positivity⟩
  | some (r,L),F,p =>
    let h := p r L rfl
    let enc := h.choose_spec.2.2
    let provision := AxisLift.supply l _ (permBase L) (internal L) (internal_all L)
      h.choose h.choose_spec.1 h.choose_spec.2.1 enc.choose enc.choose_spec w.toWindow law room
    compare law w count room bs R q F provision

theorem test_iff (F : Motion s X Y) (alloc : Allocation l n c ε s) (g : Perm α) :
    Has (test law w count room bs R q F alloc).state g ↔ wanted F R g :=
  ((test law w count room bs R q F alloc).exactSet g).symm

theorem agrees (F : Motion s X Y) (alloc : Allocation l n c ε s)
    (m : Perm α → List (Perm α) → Bool)
    (yes : ∀ g A, m g A = true ↔ g ∈ groupOf A) (g : Perm α) :
    Has (test law w count room bs R q F alloc).state g ↔ Has (F.test m R) g :=
  (test_iff law w count room bs R q F alloc g).trans (F.test_correct m R yes q g).symm

end QIso.KnownSweep

