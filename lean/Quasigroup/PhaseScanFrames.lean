import Quasigroup.PhaseScanModel
import Quasigroup.RowString

/-! Compute the moved key by pullback and its phase change by a single evaluation at the new base. The signs below use a left action. -/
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

def transport (B : Deck X) (S : List G) (g : G) (a : Key X n) : Key X n × ZMod n :=
  let y := base B S (g • a.1)
  let f := values a.1 S a.2
  let w := fun z => f (g⁻¹ • z)
  ((y,encode y S w),-w y)

omit [NeZero n] in
theorem eval_key {a : Key X n} {i : Row A X (ZMod n)} (h : Models S a i)
    {y : X} (hy : name A y = i.pos) :
    values a.1 S a.2 y = i.value y - i.value a.1 := by
  rw [←h.2]
  exact (from_row r i h.1).agree (by simp [encode]) ((on_orbit r).mpr (hy.trans h.1))

omit [NeZero n] in
theorem pullback {a : Key X n} {i : Row A X (ZMod n)} (h : Models S a i)
    (g : G) {y : X} (hy : name A y = (d.send g i).pos) :
    values a.1 S a.2 (g⁻¹ • y) = (d.send g i).value y - d.offset g i - i.value a.1 := by
  have e : name A (g⁻¹ • y) = i.pos :=
    (d.same_orbit g i (g⁻¹ • y)).mp (by rwa [smul_inv_smul])
  have t := d.carry g i e
  rw [smul_inv_smul] at t
  rw [eval_key r h e,t,add_sub_cancel_right]

omit [NeZero n] in
theorem target {a : Key X n} {i : Row A X (ZMod n)} (h : Models S a i) (g : G) :
    (d.send g i).pos = name A (base B S (g • a.1)) :=
  ((d.same_orbit g i a.1).mpr h.1.symm).symm.trans ((on_orbit r).mp (belongs B S _)).symm

end QIso.PhaseScan

