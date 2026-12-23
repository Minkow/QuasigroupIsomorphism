import Quasigroup.WindowRunTip
import Quasigroup.WindowRunDirections

/-! Four scans of the original directions give the frame. The first two entries determine a line, and a fifth scan over the pair directions gives its mark. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Rank
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h n : ℕ}
  (D : R.Scene h r n)

def frameList := augment D.joint.simpleRank.r (original D) ∅ 4

theorem frame :
    (frameList D).length = 4 ∧ D.joint.simpleRank.Adds ∅ (frameList D) ∧
    (frameList D).toFinset ⊆ D.roots := by
  have h : 4+(∅ : Finset D.joint.Dot).card ≤ D.joint.simpleRank.r D.roots := by
    rw [card_empty]
    have := D.ranks
    have := D.root_rank
    omega
  have e := fresh D.joint.simpleRank (names := original D) (by rw [roots]) h
  dsimp only at e
  rw [roots] at e
  exact e

def seeds (large : 2 ≤ r) : D.Seeds := by
  let l := frameList D
  have length : l.length = 4 := (frame D).1
  have f : D.joint.simpleRank.Adds ∅ l := (frame D).2.1
  have sub : l.toFinset ⊆ D.roots := (frame D).2.2
  let a := l[0]'(by omega)
  let b := l[1]'(by omega)
  have ha : a ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  have hb : b ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  have mark := third D (sub ha) (sub hb) (two _ l length f) large
  exact ⟨l.toFinset,sub,l.toFinset_card_le.trans_eq length,
    by simpa only [Rank.Adds,union_empty,Rank.empty,add_zero,length] using f,
    a,b,tip D.joint.simpleRank.r (directions D) a b,ha,hb,marked _ mark⟩

theorem frame_scans : 4 * (original D).length + (directions D).length ≤
    5 * D.pairSet.card := by
  have h : (original D).length ≤ (directions D).length := List.length_filter_le _ _
  rw [total] at h ⊢
  omega

end QIso.WindowRun

