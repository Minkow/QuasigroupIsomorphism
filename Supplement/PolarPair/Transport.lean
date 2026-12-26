import Supplement.PolarPair.Slide

/-!
# Conjugation and rescaling

The coefficient on the translation parameter uses the involution.
On a long root the coefficient is the norm of the same scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

variable {f : V ≃ₗ[K] V}

theorem Slide.conj (a : Slide O x w t g) (u : f ∈ fullGroup O) :
    Slide O (f x) (f w) t (f*g*f⁻¹) := by
  intro v
  obtain ⟨z,rfl⟩ := f.surjective v
  change f (g (f.symm (f z))) = _
  rw [f.symm_apply_apply,a,map_add,map_add,map_smul,u.1]
  exact congrArg (fun b => f z + b + (t * O.B x z) • f x)
    (step_move O x w ⟨f,u⟩ z)

theorem Short.conj (a : Short O x w g) (u : f ∈ fullGroup O) :
    Short O (f x) (f w) (f*g*f⁻¹) := (a.slide.conj u).short

theorem Long.conj (a : Long O x t g) (u : f ∈ fullGroup O) :
    Long O (f x) t (f*g*f⁻¹) := by
  have v := a.slide.conj u
  rw [map_zero] at v
  exact v.long

theorem Short.commutes (a : Short O x w g) (u : f ∈ fullGroup O)
    (fx : f x = x) (fw : f w = w) : Commute f g := by
  have t := a.conj u
  rw [fx,fw] at t
  exact mul_inv_eq_iff_eq_mul.mp (LinearEquiv.ext (fun v => (t v).trans (a v).symm))

theorem Slide.commutes (a : Slide O x w t g) (u : f ∈ fullGroup O)
    (fx : f x = x) (fw : f w = w) : Commute f g := by
  have r := a.conj u
  rw [fx,fw] at r
  exact mul_inv_eq_iff_eq_mul.mp (LinearEquiv.ext (fun v => (r v).trans (a v).symm))

theorem Slide.scale {c : K} (a : Slide O (c • x) w t g) :
    Slide O x (O.s.σ c • w) (t*c*O.s.σ c) g := by
  intro v
  rw [a,step,step,O.B.scale_left,O.B.scale_left,O.twist,O.s.invol]
  simp only [smul_smul]
  rw [mul_comm (O.s.σ c) (O.B x v),
    show O.s.σ O.s.η * O.B w v * c = O.s.σ O.s.η * (c*O.B w v) by ring,
    show t * (O.B x v * O.s.σ c) * c = t*c*O.s.σ c * O.B x v by ring]

theorem Short.scale {c : K} (a : Short O (c • x) w g) :
    Short O x (O.s.σ c • w) g := by
  have t := a.slide.scale
  rw [zero_mul,zero_mul] at t
  exact t.short

theorem Long.scale {c : K} (a : Long O (c • x) t g) :
    Long O x (t*c*O.s.σ c) g := by
  have u := a.slide.scale
  rw [smul_zero] at u
  exact u.long

theorem Long.add (a : Long O x t g) (b : Long O x d h) (s : Singular O x) :
    Long O x (t+d) (g*h) := by
  have u := a.slide.mul b.slide s (O.B.zero_right _) (O.B.zero_right _)
  rw [zero_add,O.B.zero_left,mul_zero,add_zero] at u
  exact u.long

theorem Slide.difference (a : Slide O x w t g) (b : Slide O x w d h)
    (s : Singular O x) (m : O.B x w = 0) : Long O x (t-d) (g*h⁻¹) := by
  intro v
  obtain ⟨u,rfl⟩ := h.surjective v
  change g (h.symm (h u)) = _
  have eq : O.B x (h u) = O.B x u := by
    rw [b,O.B.add,O.B.add,O.B.scale,s.1,mul_zero,add_zero,step_orth O x w s.1 m,add_zero]
  rw [h.symm_apply_apply,eq,b,a,sub_mul,sub_smul]
  abel

end QIso.Supplement.PolarPair
