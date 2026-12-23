import Quasigroup.TrimEmbed
import Quasigroup.HyperbolicNatural

/-! Normalize a scalar multiple of the form before choosing hyperbolic pairs. The marked case already has trivial involution. In characteristic two the orthogonal branch includes unmarked alternating input. -/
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

open Sesqui

def Standard (s : Shape K) : Prop :=
  ((2 : K) ≠ 0 ∧ s = alternatingShape K) ∨ s = quadraticShape K ∨
  ((∃ z, s.σ z ≠ z) ∧ s.η = -1)

theorem same (a b : Shape K) (x : a.σ = b.σ) (y : a.η = b.η) : a = b := by
  cases a
  cases b
  congr

theorem untwisted (h : ∀ z, s.σ z = z) : Standard s := by
  have e : s.σ = RingEquiv.refl K := RingEquiv.ext h
  have w := s.norm
  rw [h] at w
  by_cases q : s.η = -1
  · exact Or.inr (Or.inl (same _ _ e q))
  have m : s.η = 1 := by
    apply sub_eq_zero.mp
    have z : (s.η - 1)*(s.η + 1) = 0 := by
      rw [sub_mul,mul_add,w,one_mul,mul_one,add_comm,sub_self]
    exact (mul_eq_zero.mp z).resolve_right fun r => q (eq_neg_of_add_eq_zero_left r)
  refine Or.inl ⟨?_,same _ _ e m⟩
  intro t
  exact q (m.trans (eq_neg_of_add_eq_zero_left (by rwa [←one_add_one_eq_two] at t)))

theorem hermitian (h : s.η = -1) :
    s = hermitianShape s.σ s.invol := same _ _ rfl h

theorem adjust (h : ∃ z, s.σ z ≠ z) :
    ∃ c : K, c ≠ 0 ∧ s.σ c = c * (-s.η) := by
  by_cases e : s.η = 1
  · obtain ⟨z,x⟩ := h
    refine ⟨s.σ z - z,sub_ne_zero.mpr x,?_⟩
    rw [map_sub,s.invol,e,mul_neg_one,neg_sub]
  refine ⟨1 - s.σ s.η,sub_ne_zero.mpr ?_,?_⟩
  · intro m
    exact e (by rw [←s.invol s.η,←m,map_one])
  rw [map_sub,map_one,s.invol,mul_neg,sub_mul,one_mul,mul_comm (s.σ _),s.norm,neg_sub]

end QIso.Trim

