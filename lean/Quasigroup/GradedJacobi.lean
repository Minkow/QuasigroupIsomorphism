import Quasigroup.DoubleConjugation

/-! Truncate at weight i+j+k+1. All commutations needed for the
group identity then follow from the same weight inequality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

abbrev modNext (H : Subgroup G) [H.Normal] (n : ℕ) := QuotientGroup.mk' (level H (n+1))

theorem combine (a : x ∈ level H i) (b : y ∈ level H j) : ⁅x,y⁆ ∈ level H (i+j) :=
  weight H i j (commutator_mem_commutator a b)

theorem gone (a : x ∈ level H i) (b : n < i) : modNext H n x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (decrease H b a)

theorem commute (a : x ∈ level H i) (b : y ∈ level H j) (hi : n < i+j) :
    Commute (modNext H n x) (modNext H n y) := by
  rw [←commutatorElement_eq_one_iff_commute,←map_commutatorElement]
  exact gone (combine a b) hi

theorem jacobi (a : x ∈ level H i) (b : y ∈ level H j) (c : z ∈ level H k)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    modNext H (i+j+k) ⁅x,⁅y,z⁆⁆ =
      modNext H (i+j+k) (⁅y,⁅x,z⁆⁆ * ⁅⁅x,y⁆,z⁆) := by
  simp only [map_mul,map_commutatorElement]
  apply jacobi_exact
  · exact commute (combine a b) (combine b (combine a c)) (by omega)
  · exact commute (combine a b) (combine a c) (by omega)
  · exact commute (combine a b) (combine b c) (by omega)
  · exact commute (combine (combine a b) c) (combine a c) (by omega)
  · exact commute (combine (combine a b) c) (combine b c) (by omega)
  exact commute (combine a c) (combine b c) (by omega)

theorem distribute_right (x y z : G) : ⁅x,y*z⁆ = ⁅x,y⁆ * byElt y ⁅x,z⁆ := by
  simp only [commutatorElement_def,byElt]
  group

theorem bilinear (a : x ∈ level H i) (b : y ∈ level H j) (c : z ∈ level H j)
    (p : 0 < j) :
    modNext H (i+j) ⁅x,y*z⁆ = modNext H (i+j) (⁅x,y⁆*⁅x,z⁆) := by
  have eq := commute (n := i+j) b (combine a c) (by omega)
  rw [distribute_right,map_mul,map_mul,byElt,map_mul,map_mul,map_inv,eq.eq,mul_inv_cancel_right]

end QIso.Weighted
