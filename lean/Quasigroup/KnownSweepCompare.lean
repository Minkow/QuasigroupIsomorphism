import Quasigroup.KnownSweepColors
import Quasigroup.KnownBoardSupply
import Quasigroup.AxisLiftCache

/-! Apply the comparison at the subgroup of the source coset, then translate the projected answer back. The rectangular test can discard the entire coset. -/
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

def wanted (F : Motion s X Y) (R : X → Y → Prop) (g : Perm α) :=
  ∃ h : Has s g, ∀ x, R x (F.act g h x)

def compare (F : Motion (some (r,L)) X Y) (p0 : AxisLift.Prepared (groupOf L) l n c ε) :
    Output (wanted F R) n c ε := by
  letI := F.action
  let p := p0.joint
  let a := transport p.cover law _ (permBase L) p.generate w
    (Nat.card_eq_fintype_card.trans_le count) room p.order p.mass
    (row R) (fun x => column R (F.front x)) bs (by simpa using count)
    (p.length w.big) p0.extra p0.bound
  refine ⟨Records.shift r (Sims.push (groupOf L).subtype a.state),a.costSoFar,?_,
    (a.compact.push _).shift r,a.bounded⟩
  intro g
  rw [Records.shift_eq,Sims.push_iff]
  symm
  constructor
  · rintro ⟨x,v,e⟩
    obtain rfl := show g = r*x.val by
      rw [show x.val = r⁻¹*g from e,mul_inv_cancel_left]
    refine ⟨Motion.move r x,fun y => ?_⟩
    rw [← F.slope_act]
    exact (square R q _ _).mpr ((a.exactSet x).mpr v y)
  rintro ⟨h,u⟩
  obtain ⟨a',v,rfl⟩ := mem_coset.mp (show g ∈ coset r (groupOf L) from h)
  refine ⟨⟨a',v⟩,(a.exactSet _).mp ?_,by simp⟩
  intro x
  apply (square R q _ _).mp
  change R x (F.front (F.slope ⟨a',v⟩ x))
  rw [F.slope_act]
  exact u x

end QIso.KnownSweep

