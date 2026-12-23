import Quasigroup.CorrectedGenerators
import Quasigroup.NilUnits
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! One step between consecutive quotient rings in a star-stable
filtration. Any lift of a solution below gives a legitimate instance
of the affine obstruction test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} {B : Type v} [Ring R] [Ring B]

variable [StarRing R] [StarRing B]
open Layer

structure Step (R : Type u) (B : Type v) [Ring R] [Ring B] [StarRing R] [StarRing B] where
  π : R →+* B
  onto : Function.Surjective π
  star_map : ∀ x, π (star x) = star (π x)
  square : ∀ x y, π x = 0 → π y = 0 → x*y = 0

namespace Step
variable (D : Step R B)

abbrev project := Units.map D.π.toMonoidHom

def layer : Layer R where
  J := TwoSidedIdeal.ker D.π
  stable h := (TwoSidedIdeal.mem_ker _).mpr (by
    rw [D.star_map,(TwoSidedIdeal.mem_ker _).mp h,star_zero])
  square h t := D.square _ _ ((TwoSidedIdeal.mem_ker _).mp h) ((TwoSidedIdeal.mem_ker _).mp t)

theorem in_layer (x : R) : x ∈ D.layer.J ↔ D.π x = 0 := TwoSidedIdeal.mem_ker D.π

theorem up : Function.Surjective D.project := by
  apply units_onto _ D.onto
  intro x h
  exact ⟨2,by rw [pow_two,D.square _ _ h h]⟩

theorem norm_map (x : Rˣ) : D.π (norm x) = norm (D.project x) := by
  rw [norm,map_mul,D.star_map]
  rfl

theorem first (x : Rˣ) (h : R) : norm x - h ∈ D.layer.J ↔ norm (D.project x) = D.π h := by
  rw [D.in_layer,map_sub,D.norm_map,sub_eq_zero]

theorem approx (g : Rˣ) : g ∈ D.layer.approx ↔ D.project g ∈ exactGroup B := by
  change norm g - 1 ∈ D.layer.J ↔ norm _ = 1
  rw [D.first,map_one]

theorem image : D.layer.approx.map D.project = exactGroup B := by
  ext y
  obtain ⟨x,rfl⟩ := D.up y
  constructor
  · rintro ⟨a,ha,e⟩
    rw [← e]
    exact (D.approx _).mp ha
  intro h
  exact ⟨_,(D.approx _).mpr h,rfl⟩

theorem kernel (g : Rˣ) : D.project g = 1 ↔ D.layer.reduce g = 1 := by
  rw [D.layer.trivial,D.in_layer,map_sub,map_one,sub_eq_zero,Units.ext_iff]
  rfl

theorem reject (h : R) (no : ¬∃ y, norm y = D.π h) : ¬∃ x, norm x = h := by
  rintro ⟨x,rfl⟩
  exact no ⟨_,(D.norm_map x).symm⟩

theorem solve {y : Bˣ} (h : R) (hs : star h = h) (rep : norm y = D.π h)
    {x : Rˣ} (lift : D.project x = y) :
    ∃ ok : norm x - h ∈ D.layer.J,
      let q := D.layer.origin x h ok hs
      (∃ v, (D.layer.centered q).error v = -q) ↔ ∃ u, norm u = h := by
  have ok := (D.first _ _).mpr (lift.symm ▸ rep)
  exact ⟨ok,D.layer.complete _ _ ok hs⟩

end Step
end QIso.Congruence
