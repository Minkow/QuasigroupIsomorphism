import Quasigroup.PhaseScanAction

/-! All original translations fix the row identifiers. Their actual offsets are exactly the image of the character matrix, even for nonfree orbits. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
variable [DecidableEq X] [Fintype X]
open FlagScan
variable {B : Deck X}
include r

theorem translation {g : G} {v : A} (h : d.IsTranslation g v) :
    (action r n B).perm g = 1 ∧
    (action r n B).offset g = imageRows (action r n B).L v := by
  have t : (action r n B).perm g = 1 :=
    Equiv.ext fun i => (model r n B).injective
      ((perm_eq r g i).trans (Shifts.Normalizer.fixed_row h _))
  refine ⟨t,funext fun i => ?_⟩
  rw [phase_eq,t,Equiv.Perm.one_apply,add_sub_cancel_right]
  exact congrFun (Shifts.Normalizer.translation_offset h (ZMod n)) (model r n B i)

theorem layer : (action r n B).Layer (groupOf S) := by
  constructor
  · intro g m
    obtain ⟨v,h⟩ := r.sound g m
    exact (translation r h).1
  · intro g m
    obtain ⟨v,h⟩ := r.sound g m
    exact ⟨v,(translation r h).2⟩
  intro v
  obtain ⟨g,m,h⟩ := r.onto v
  exact ⟨g,m,(translation r h).2⟩

end QIso.PhaseScan

