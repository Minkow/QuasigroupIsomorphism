import Supplement.PolarPair.Maximal
import Supplement.PolarPair.Span
import Supplement.PolarPair.Bundle

/-!
# Nonzero coefficients in the anisotropic part

If the coefficient on the pivot vanished, the image of the
opposite singular vector would force the parameter to be singular.
In dimension one use the same nonzero basis vector twice.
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
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 4 ≤ n}

theorem tail_coefficient (a : Anisotropic C) {b : C.W} (nz : b ≠ 0)
    (s : Singular O y) (d : O.B x y ≠ 0) (p : O.B y (tail C b) = 0)
    (r : Slide O x (tail C b) t g) (h : g ∈ Recognition.Derived O) : t ≠ 0 := by
  rintro rfl
  have l := s.image (inside O h)
  rw [r.short,step,O.B.flip_zero p,mul_zero,zero_smul,add_zero] at l
  have e := l.add (s.scale (-1)) (by
    rw [O.B.scale,O.B.add_left,O.B.scale_left,s.1,O.B.flip_zero p]; ring)
  rw [neg_one_smul,add_comm y,add_assoc,add_neg_cancel,add_zero] at e
  have v := e.scale (O.B x y)⁻¹
  rw [inv_smul_smul₀ d] at v
  exact nz (a.off_tail _ v)

theorem two_parameters (C : Chart O n) (few : finrank K C.W ≤ 2) :
    ∃ b : Fin 2 → C.W, (∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) →
      ∀ u, tail C u ∈ U) ∧ (0 < finrank K C.W → ∀ i, b i ≠ 0) := by
  obtain ⟨b,k⟩ := padding C few
  by_cases e : 0 < finrank K C.W
  · letI : FiniteDimensional K C.W := Module.Finite.of_finite
    haveI := finrank_pos_iff.mp e
    obtain ⟨w,nw⟩ := exists_ne (0 : C.W)
    refine ⟨fun i => if b i = 0 then w else b i,?_,?_⟩
    · intro U p
      apply k U
      intro i
      by_cases u : b i = 0
      · rw [u,map_zero]
        exact U.zero_mem
      simpa only [if_neg u] using p i
    intro _ i
    dsimp only
    split
    · exact nw
    assumption
  exact ⟨b,k,fun h => (e h).elim⟩

end QIso.Supplement.PolarPair
