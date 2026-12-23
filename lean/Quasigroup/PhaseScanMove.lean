import Quasigroup.PhaseScanFrames

/-! Correctness of key transport. The origin correction is a coboundary with the source phase positive and target phase negative. -/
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

omit [NeZero n] in
theorem moved {a : Key X n} {i : Row A X (ZMod n)} (h : Models S a i) (g : G) :
    Models S (transport B S g a).1 (d.send g i) := by
  let y := base B S (g • a.1)
  have e : name A y = (d.send g i).pos := (target r h g).symm
  refine ⟨e.symm,?_⟩
  change encode y S (d.send g i).value = encode y S (fun z => values a.1 S a.2 (g⁻¹ • z))
  apply List.map_congr_left
  intro k hk
  have u : name A (k • y) = (d.send g i).pos :=
    ((on_orbit r).mp (step (subset_closure hk) (start S y))).trans e
  dsimp only
  rw [pullback r h g u,pullback r h g e]
  abel

omit [NeZero n] in
theorem adjusted {a : Key X n} {i : Row A X (ZMod n)} (h : Models S a i) (g : G) :
    (transport B S g a).2 = d.offset g i + i.value a.1 -
      (d.send g i).value (transport B S g a).1.1 := by
  let y := base B S (g • a.1)
  have e : name A y = (d.send g i).pos := (target r h g).symm
  change -values a.1 S a.2 (g⁻¹ • y) = d.offset g i + i.value a.1 - (d.send g i).value y
  rw [pullback r h g e]
  abel

theorem valid_move (a : Index n B S) (g : G) : (transport B S g a.val).1 ∈ keys n B S := by
  have h := moved r (B := B) (models r a) g
  refine key_mem.mpr ⟨same (belongs B S (g • a.val.1)),?_⟩
  rw [←h.2]
  exact accepted r _ h.1

end QIso.PhaseScan

