import Supplement.PolarPair.Admissible

/-!
# One coefficient suffices

A fixed-field element is a difference of three norms. When the
trace is identically zero, the involution is the identity and
squaring is bijective. This gives the missing long roots also in
the binary symplectic case.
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

theorem trace_zero (σ : K ≃+* K) (h : ∀ a, a + σ a = 0) (a : K) :
    σ a = a ∧ -a = a := by
  have e := h 1
  rw [map_one] at e
  have z : a+a = 0 := by rw [show a+a = (1+1)*a by ring,e,zero_mul]
  exact ⟨add_left_cancel ((h a).trans z.symm),neg_eq_of_add_eq_zero_right z⟩

theorem three_norms [Finite K] (σ : K ≃+* K) (u : ∀ c, σ (σ c) = c)
    (r : K) (fixed : σ r = r) :
    ∃ a b c : K, r = a * σ a - b * σ b - c * σ c := by
  by_cases h : ∀ x, x + σ x = 0
  · have inj : Function.Injective (fun a : K => a ^ 2) := by
      intro a b e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with m|m
      · exact m
      exact m.trans (trace_zero σ h b).2
    obtain ⟨a,e⟩ := Finite.surjective_of_injective inj r
    refine ⟨a,0,0,?_⟩
    rw [(trace_zero σ h a).1,zero_mul,sub_zero,sub_zero,←sq]
    exact e.symm
  obtain ⟨b,m⟩ := not_forall.mp h
  let z := r*b/(b+σ b)
  have l : z+σ z = r := by
    unfold z
    rw [map_div₀,map_mul,map_add,u,fixed,add_comm (σ b) b,←add_div,←mul_add,mul_div_cancel_right₀ _ m]
  exact ⟨z+1,z,1,by rw [map_add,map_one]; linear_combination -l⟩

structure Seed (O : Model K V) (d : K) : Prop where
  good : Admits O d
  covers : ∀ t, Admits O t → ∃ a b c,
    t = d*a*O.s.σ a - d*b*O.s.σ b - d*c*O.s.σ c

theorem seed [Finite K] (O : Model K V) : ∃ d, Seed O d := by
  by_cases e : ∀ t, Admits O t → t = 0
  · exact ⟨0,admissible_zero O,fun t m => ⟨0,0,0,by simp [e t m]⟩⟩
  push Not at e
  obtain ⟨d,b,n⟩ := e
  refine ⟨d,b,fun t u => ?_⟩
  have r : O.s.σ (t / d) = t / d := by
    have nz : O.s.η ≠ 0 := fun z => by
      have v := O.s.norm
      rw [z,zero_mul] at v
      exact zero_ne_one v
    rw [map_div₀,b.equation,u.equation,mul_div_mul_right _ _ nz]
  obtain ⟨a,c,f,z⟩ := three_norms O.s.σ O.s.invol _ r
  refine ⟨a,c,f,?_⟩
  have y := (div_eq_iff n).mp z
  rw [y]
  ring

end QIso.Supplement.PolarPair
