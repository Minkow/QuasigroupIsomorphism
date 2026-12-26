import Supplement.ProjectiveLine.Field

/-!
# Semilinear representatives of point matchings

The affine parameter determines the field twist. Extending on the
two chosen vectors gives a semilinear map on the entire space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
namespace Chart
variable [Finite V] (C D : Chart K V) (dim : finrank K V = 2)
include dim

theorem realize (σ : K ≃+* K) :
    ∃ H : Coordinates K V K V, ∀ a b : K, H.e (a • C.x + b • C.y) = σ a • D.x + σ b • D.y := by
  choose i j w using C.expand dim
  let F (v : V) := σ (i v) • D.x + σ (j v) • D.y
  have l {a b : K} {v : V} (h : a • C.x + b • C.y = v) :
      F v = σ a • D.x + σ b • D.y := by
    obtain ⟨r,t⟩ := C.apart.coeff C.nz ((w v).trans h.symm)
    unfold F
    rw [r,t]
  have add (u v : V) : F (u+v) = F u + F v := by
    have e : (i u+i v) • C.x + (j u+j v) • C.y = u+v := by
      rw [add_smul,add_smul,add_add_add_comm,w,w]
    rw [l e,map_add,map_add,add_smul,add_smul,add_add_add_comm]
  have smul (c : K) (u : V) : F (c • u) = σ c • F u := by
    have e : (c*i u) • C.x + (c*j u) • C.y = c • u := by
      rw [mul_smul,mul_smul,←smul_add,w]
    rw [l e,map_mul,map_mul,mul_smul,mul_smul,←smul_add]
  have mono (x : V) (z : F x = 0) : x = 0 := by
    have e : F x = σ 0 • D.x + σ 0 • D.y := by rw [z,map_zero,zero_smul,zero_smul,zero_add]
    obtain ⟨a,b⟩ := D.apart.coeff D.nz e
    have h := w x
    rw [σ.injective a,σ.injective b,zero_smul,zero_smul,zero_add] at h
    exact h.symm
  obtain ⟨H,t⟩ := semilinear_coordinates σ F add smul mono rfl
  exact ⟨H,fun _ _ => (t _).trans (l rfl)⟩

variable {e : OrdinaryPoint K V ≃ OrdinaryPoint K V}

theorem covers (σ : K ≃+* K) (inf : e C.infinity = D.infinity)
    (h : ∀ t, e (C.point t) = D.point (σ t)) :
    ∃ H : Coordinates K V K V, ∀ X : OrdinaryPoint K V, ∀ x ∈ X.line, H.e x ∈ (e X).line := by
  obtain ⟨H,t⟩ := C.realize D dim σ
  refine ⟨H,fun X v m => ?_⟩
  by_cases k : X = C.infinity
  · subst X
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp m
    have w := t a 0
    rw [zero_smul,add_zero,map_zero,zero_smul,add_zero] at w
    rw [inf,w]
    exact D.infinity.line.smul_mem _ D.top_mem
  obtain ⟨r,rfl⟩ := C.finite_point dim k
  obtain ⟨a,u⟩ := mem_span_singleton.mp m
  change a • (r • C.x + C.y) = v at u
  rw [h,←u,smul_add,smul_smul,t,map_mul,mul_smul,←smul_add]
  exact (D.point _).line.smul_mem _ (D.mem _)

end Chart
end QIso.Supplement.ProjectiveLine
