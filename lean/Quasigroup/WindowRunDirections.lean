import Quasigroup.SceneFrame

/-! The list scanned for a mark consists only of pair directions. There is no search over arbitrary subsets of point codes. -/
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

theorem realized (z : ↥D.pairSet) :
    ∃ c, ¬D.joint.Has ∅ c ∧ D.joint.direction ∅ c = z.val := by
  letI := Fintype.ofFinite (R.Code h r)
  obtain ⟨c,hc,e⟩ := mem_image.mp z.property
  obtain ⟨_,_,live,_⟩ := (mem_filter.mp hc).2
  exact ⟨c,live,e⟩

def directions := D.pairSet.attach.toList.map (fun z => (⟨z.val,realized D z⟩ : D.joint.Dot))

theorem total : (directions D).length = D.pairSet.card := by
  simp [directions]

theorem listed (a : D.joint.Dot) : a ∈ directions D ↔ a.val ∈ D.pairSet := by
  constructor
  · intro ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact z.property
  exact fun ha => List.mem_map.mpr ⟨⟨a.val,ha⟩,by simp,rfl⟩

def original := (directions D).filter fun a => decide (a.val ∈ D.originalsSet)

theorem roots : (original D).toFinset = D.roots := by
  ext a
  simp only [original,List.mem_toFinset,List.mem_filter,listed,decide_eq_true_eq,
    Rank.Scene.roots,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨D.original_subset h,h⟩⟩

theorem third {a b : D.joint.Dot}
    (ha : a ∈ D.roots) (hb : b ∈ D.roots) (ne : a ≠ b) (large : 2 ≤ r) :
    ∃ c ∈ directions D, D.joint.simpleRank.Interior ∅ a b c := by
  have sub : ({a,b} : Finset D.joint.Dot) ⊆ D.roots := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨P,sz,on⟩ := D.lift_roots sub
  have two := sz.trans card_le_two
  obtain ⟨c,hc,e⟩ := D.third_point (two.trans large) (on _ (by simp : a ∈ ({a,b} : Finset _)))
    (on _ (by simp : b ∈ ({a,b} : Finset _))) (D.joint.simple_apart ne)
  refine ⟨_,(listed D _).mpr ?_,D.joint.simple_interior e⟩
  letI := Fintype.ofFinite (R.Code h r)
  exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,P,two,hc⟩,rfl⟩

end QIso.WindowRun

