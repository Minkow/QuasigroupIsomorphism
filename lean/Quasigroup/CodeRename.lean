import Quasigroup.RankRename

/-! Reindex every point code, its auxiliary list and the common
contraction. This is a bijection on codes before simplification. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset Code
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y} (u : R.Rename N) {h r : ℕ}

def push (c : R.Code h r) : N.Code h r where
  P := c.P.image u.e
  U := c.U.map u.e
  pt := u.e c.pt
  size := card_image_le.trans c.size
  cost := by rw [List.length_map,← u.rank]; exact c.cost
  fresh := (u.free _ _).mp c.fresh
  support := by rw [u.send_list,← image_union,← u.has]; exact c.support
  nonzero := by
    rw [u.send_list,← u.has,List.map_eq_nil_iff]
    exact c.nonzero

theorem recovers (c : R.Code h r) : u.symm.push (u.push c) = c := by
  cases c
  simp [push,symm,image_image]

def codes (h r : ℕ) : R.Code h r ≃ N.Code h r where
  toFun := u.push
  invFun := u.symm.push
  left_inv := u.recovers
  right_inv := u.symm.recovers

theorem source (I : Finset (R.Code h r)) :
    data (I.image (u.codes h r)) = (data I).image u.e := by
  rw [data,data,image_biUnion,biUnion_image]
  congr 1
  funext c
  change c.P.image u.e ∪ (c.U.map u.e).toFinset = _
  rw [u.send_list,image_union]

def reader (f : R.Code h r → X) (c : N.Code h r) : Y :=
  u.e (f ((u.codes h r).symm c))

theorem reader_at (f : R.Code h r → X) (c : R.Code h r) :
    u.reader f (u.codes h r c) = u.e (f c) := by rw [reader,Equiv.symm_apply_apply]

theorem realized {I : Finset (R.Code h r)} {l : List X} {f : R.Code h r → X}
    (F : Realizes I l f) :
    Realizes (I.image (u.codes h r)) (l.map u.e) (u.reader f) := by
  constructor
  · rw [u.source]
    exact (u.free _ _).mp F.fresh
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    rw [u.reader_at,u.send_list]
    change N.Has (c.P.image u.e ∪ _) _
    rw [← image_union,← u.has]
    exact F.support _ hc
  intro d hd
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
  rw [u.reader_at,u.send_list]
  change N.Link ((c.U.map u.e).toFinset ∪ _) (u.e c.pt) _
  rw [u.send_list,← image_union,← u.linked]
  exact F.link _ hc

theorem realized_rank (I : Finset (R.Code h r)) (l : List X) (f : R.Code h r → X) :
    (R.cut l.toFinset).r (I.image f) =
      (N.cut (l.map u.e).toFinset).r ((I.image (u.codes h r)).image (u.reader f)) := by
  rw [u.send_list,(u.cut l.toFinset).rank,image_image,image_image]
  congr 2
  funext c
  exact (u.reader_at f c).symm

end QIso.Geometry.Rank.Rename
