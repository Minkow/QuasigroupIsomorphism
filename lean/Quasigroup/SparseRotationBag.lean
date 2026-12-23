import Quasigroup.RotationCode
import Mathlib.Data.Multiset.Sort

/-! A count string is stored as an unordered collection of occupied positions with their colors, with one occurrence per original point. The two orders serve only for sorting. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

abbrev Bag (R : Type u) (Z : Type v) := Multiset (R × Z)
abbrev Label (R : Type u) (Z : Type v) := List (R ×ₗ Z)

def counts (W : Bag R Z) (j : R) (z : Z) : ℤ := (W.count (j,z) : ℤ)

def support (W : Bag R Z) := (W.map Prod.fst).toFinset

omit [AddCommGroup R] [LinearOrder Z] in
theorem occupied {W : Bag R Z} {a : R} : a ∈ support W ↔ ∃ z, (a,z) ∈ W := by
  rw [support,Multiset.mem_toFinset,Multiset.mem_map]
  exact ⟨by rintro ⟨⟨_,z⟩,m,rfl⟩; exact ⟨z,m⟩,by rintro ⟨z,m⟩; exact ⟨(a,z),m,rfl⟩⟩

omit [AddCommGroup R] in
theorem positive {W : Bag R Z} {a : R} : a ∈ support W ↔ ∃ z, 0 < counts W a z := by
  simp only [occupied,counts,Int.natCast_pos,Multiset.count_pos]

omit [AddCommGroup R] in
theorem ext {W V : Bag R Z} : counts W = counts V ↔ W = V := by
  constructor
  · intro e
    refine Multiset.ext' ?_
    rintro ⟨a,z⟩
    exact Int.ofNat_inj.mp (congrFun (congrFun e a) z)
  · exact fun e => congrArg counts e

def translate (a : R) (W : Bag R Z) := W.map fun y => (y.1-a,y.2)

theorem rotate_counts (W : Bag R Z) (a : R) :
    counts (translate a W) = rotate (counts W) a := by
  funext j z
  let f := fun y : R × Z => (y.1-a,y.2)
  have inj : Function.Injective f := fun y z e => Prod.ext
    (sub_left_inj.mp (congrArg Prod.fst e)) (show (f y).2 = (f z).2 from congrArg Prod.snd e)
  have h := Multiset.count_map_eq_count' f W inj (j+a,z)
  have eq : f (j+a,z) = (j,z) := Prod.ext (add_sub_cancel_right _ _) rfl
  rw [eq] at h
  exact congrArg Int.ofNat h

end QIso.SparseRotation

