import Quasigroup.BatchBaseRead

/-! Use the saved record itself for the old matrices. The new axis is included in the same volume estimate and the new cover projects to the prescribed group of the plan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))

include room in
theorem old_volume : Carry.volume R ≤ 2 * Real.logb 2 n := by
  change Entropy.Window.logOrder v.V + Carry.volume R ≤ _ at room
  exact (le_add_of_nonneg_left (axis_nonneg v)).trans room

def previous (y : Carry.Hit o) : WideBoard.Model y.group R n c ε :=
  let q : PointCode.FundedBy y.group t.data n c ε :=
    PointCode.paid law ambient (old_volume room) o t y.r y.L y.record
  ⟨q.model,q.numbers.1,q.numbers.2,fun g => PointCode.read t.data g.val,fun _ _ => Iff.rfl,
    old_volume room⟩

include ambient in
theorem small (y : Carry.Hit o) :
    Factors.bits y.group ≤ (Real.logb 2 n + 1)*Real.logb 2 n := by
  have h : H.level ≤ Real.logb 2 n :=
    logCount_mono ((Finset.card_le_univ H.S).trans ambient)
  exact y.bits.trans (by nlinarith [show 0 ≤ H.level from logCount_nonneg _])

def model : WideBoard.Model p.GroupOf (v::R) n c ε :=
  WideAxis.extend v (previous o law ambient room t (hit a b o p)) (old a b o p)
    (A.linear.comp (MonoidHom.snd _ _)) (visible a b o p)
    (small o ambient _) room

end QIso.BatchBase

