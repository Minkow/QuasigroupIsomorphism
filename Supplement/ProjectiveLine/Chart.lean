import Supplement.LinearQuotient.Presentation

/-!
# Coordinates on a projective line

A pair x,y gives the point at infinity and the affine points
represented by t x + y. We use the same notation in the source
and target, with no preferred basis.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

structure Chart (K V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  x : V
  y : V
  nz : x ≠ 0
  apart : Apart K x y

namespace Chart
variable (C : Chart K V)

theorem independent (t : K) : t • C.x + C.y ∉ (K ∙ C.x : Submodule K V) := by
  intro h
  have a : t • C.x ∈ (K ∙ C.x : Submodule K V) := mem_span_singleton.mpr ⟨t,rfl⟩
  exact C.apart (by simpa only [add_sub_cancel_left] using (K ∙ C.x : Submodule K V).sub_mem h a)

theorem nonzero (t : K) : t • C.x + C.y ≠ 0 := Apart.nz (C.independent t)

def infinity : OrdinaryPoint K V := Point.ofVec K C.nz trivial

def point (t : K) : OrdinaryPoint K V := Point.ofVec K (C.nonzero t) trivial

theorem top_mem : C.x ∈ C.infinity.line := mem_span_singleton_self _

theorem mem (t : K) : t • C.x + C.y ∈ (C.point t).line := mem_span_singleton_self _

theorem not_top (t : K) : C.point t ≠ C.infinity := by
  intro e
  have a := C.mem t
  rw [e] at a
  exact C.independent t a

theorem param {s : K} {a b : K} (h : a • C.x + b • C.y ∈ (C.point s).line) :
    a = b*s := by
  obtain ⟨d,t⟩ := Submodule.mem_span_singleton.mp h
  change d • (s • C.x + C.y) = _ at t
  rw [smul_add,smul_smul] at t
  obtain ⟨r,e⟩ := C.apart.coeff C.nz t
  rw [←r,e]

theorem injective : Function.Injective C.point := by
  intro a b e
  have m : a • C.x + (1 : K) • C.y ∈ (C.point b).line := by rw [one_smul,←e]; exact C.mem a
  exact (C.param m).trans (one_mul _)

variable [Finite V] (dim : finrank K V = 2)
include dim

theorem expand (v : V) : ∃ a b : K, a • C.x + b • C.y = v := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let U := plane K C.x C.y
  have h : (K ∙ C.x : Submodule K V) ≤ U := le_sup_left
  have lt := Submodule.finrank_mono h
  have d := finrank_span_singleton (K := K) C.nz
  have le := U.finrank_le
  have t : U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    by_contra k
    have e := Submodule.eq_of_le_of_finrank_eq h (by omega)
    exact C.apart (e.symm ▸ (show C.y ∈ U from plane_R K _ _))
  exact coords (show v ∈ U from t.symm ▸ Submodule.mem_top)

theorem finite_point {X : OrdinaryPoint K V} (h : X ≠ C.infinity) :
    ∃ t, C.point t = X := by
  obtain ⟨a,b,m⟩ := C.expand dim X.vec
  have k : b ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at m
    exact Point.distinct h (Submodule.mem_span_singleton.mpr ⟨a,m⟩)
  refine ⟨b⁻¹*a,(C.point _).same X (C.nonzero _) (C.mem _) ?_⟩
  have w := X.line.smul_mem b⁻¹ X.mem
  rwa [←m,smul_add,smul_smul,inv_smul_smul₀ k] at w

end Chart
end QIso.Supplement.ProjectiveLine
