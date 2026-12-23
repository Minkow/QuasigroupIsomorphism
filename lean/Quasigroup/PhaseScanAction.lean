import Quasigroup.PhaseScanPerm

/-! The computed permutations and offsets realize the abstract action on characters in the coordinates of the chosen bases. -/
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

theorem equivariant (c : Law n B S) (g : G) (a : Index n B S) :
    model r n B (c.perm g a) = d.send g (model r n B a) :=
  (unique_row r (c.perm g a)).unique (models r _) (moved r (B := B) (models r a) g)

noncomputable def phase (r : d.Represents (groupOf S)) (a : Index n B S) :=
  (model r n B a).value a.val.1

theorem offset_eq (c : Law n B S) (g : G) (a : Index n B S) :
    offset g a = d.offset g (model r n B a) + phase r a - phase r (c.perm g a) := by
  unfold phase
  rw [equivariant]
  exact adjusted r (B := B) (models r a) g

noncomputable def action (r : d.Represents (groupOf S)) (n : ℕ) [NeZero n] (B : Deck X) :
    Action G (Index n B S) A (ZMod n) where
  perm := (law r).perm
  offset := offset
  compose := comp (law r)
  L a := (model r n B a).L
  transport g := ⟨d.ρ g⁻¹,fun a z => by rw [equivariant,d.send_apply]⟩

theorem perm_eq (g : G) (a : Index n B S) :
    model r n B ((action r n B).perm g a) = d.send g (model r n B a) :=
  equivariant r _ g a

theorem phase_eq (g : G) (a : Index n B S) :
    (action r n B).offset g a = d.offset g (model r n B a) + phase r a -
      phase r ((action r n B).perm g a) := offset_eq r _ g a

end QIso.PhaseScan

