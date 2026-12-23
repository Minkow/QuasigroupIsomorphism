import Quasigroup.TrimEmbed

/-! Fixing a basis of the small complementary space forces a block diagonal isometry. The rectangular cross terms vanish by nondegeneracy on the complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module Clifford.Embedded
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000
variable {g : X ≃ₗ[K] X} (m : g ∈ isometries O) (h : ∀ w, g (tail C w) = tail C w)

def read (g : X ≃ₗ[K] X) : V (Fin n) K →ₗ[K] V (Fin n) K :=
  (LinearMap.fst K _ _).comp ((coord C).toLinearMap.comp (g.toLinearMap.comp (front C)))

theorem right_zero (s : Shape K) (z : V I K) : s.form z 0 = 0 := by
  have e := s.add_form z (0 : V I K) 0
  rw [zero_add] at e
  exact left_eq_add.mp e

include m h

theorem back (v : V (Fin n) K) :
    (coord C) (g (front C v)) = (read C g v,0) := by
  refine Prod.ext rfl ?_
  apply C.reg
  intro w
  have u := m.1 (tail C w) (front C v)
  rw [h,value C,value C,tail_entry,front_entry,right_zero,right_zero,
    C.zero,zero_add,zero_add] at u
  exact u

theorem read_form (x y : V (Fin n) K) :
    O.s.form (read C g x) (read C g y) = O.s.form x y := by
  have u := m.1 (front C y) (front C x)
  rw [value C,value C,back C m h,back C m h,front_entry,front_entry] at u
  exact add_right_cancel u

theorem read_injective : Function.Injective (read C g) := by
  intro x y u
  have t : front C x = front C y := g.injective
    ((coord C).injective (by rw [back C m h,back C m h,u]))
  exact congrArg Prod.fst ((front_entry C x).symm.trans
    ((congrArg (coord C) t).trans (front_entry C y)))

theorem of_fixed [Finite K] : g ∈ (polar O.s (Fin n)).map (embed C) := by
  let r := LinearEquiv.ofBijective (read C g)
    ((Finite.injective_iff_bijective).mp (read_injective C m h))
  refine ⟨r,read_form C m h,LinearEquiv.ext fun x => (coord C).injective ?_⟩
  have d : front C ((coord C) x).1 + tail C ((coord C) x).2 = x := by
    apply (coord C).injective
    rw [map_add,front_entry,tail_entry,Prod.mk_add_mk,add_zero,zero_add]
  have k := congrArg g d
  rw [map_add,h] at k
  rw [entry,←k,map_add,back C m h,tail_entry,Prod.mk_add_mk,zero_add,add_zero]
  rfl

end QIso.Trim

