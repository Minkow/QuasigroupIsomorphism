import Quasigroup.SparseRotationRebase
import Quasigroup.SparseRotationEvents

/-! The computed events realize the abstract count string rotated by the value at the chosen base point. All counts are made on positions, without stabilizer factors. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Short Shifts PhaseScan FlagScan
attribute [local instance] PhaseScan.residueOrder
universe u v w t r
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 720000

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r

theorem string_eq (a : Index n B S) (f : X → Z) :
    counts (events S a.val f) = rotate (string f (model r n B a)) (phase r a) := by
  classical
  let i := model r n B a
  have h := models r a
  have e : members S a.val.1 = Finset.univ.filter (fun y => name A y = i.pos) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem,on_orbit r,show i.pos = _ from h.1]
  funext j z
  unfold events
  rw [count_gather,e,Finset.sum_filter,rotate,string]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases u : name A y = i.pos
  · have t := eval_key r h u
    change values a.val.1 S a.val.2 y = i.value y - phase r a at t
    have v : values a.val.1 S a.val.2 y = j ↔ i.value y = j + phase r a := by
      rw [t,sub_eq_iff_eq_add]
    simp only [i] at u v
    simp only [i,if_pos u,v]
  · simp only [i] at u
    simp only [i,if_neg u]

theorem local_iff (a : Index n B S) (f h : X → Z) (g : G) :
    Compare (string f (model r n B a))
      (rotate (string h (d.send g (model r n B a))) (d.offset g (model r n B a))) ↔
    (paint n B S f).label a = (paint n B S h).label ((action r n B).perm g a) ∧
      ((paint n B S f).live a → (paint n B S h).time ((action r n B).perm g a) =
        (paint n B S f).time a + (action r n B).offset g a) := by
  rw [←perm_eq r g a,phase_eq]
  exact rebase (present _ _) (present _ _) (string_eq r a f)
    (string_eq r _ h) (d.offset g (model r n B a))

end QIso.SparseRotation

