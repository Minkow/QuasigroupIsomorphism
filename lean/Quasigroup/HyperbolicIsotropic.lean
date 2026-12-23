import Quasigroup.HyperbolicAdjoint

/-! When a rank-one direction has zero norm, the allowed parameter gives an elementary move with proportional endpoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem proportional (s : Shape K) (z x : V I K) (c : K) :
    move s z (c • z) x = x + (s.σ (s.form z x) * (c+s.star c)) • z := by
  rw [move,scale',flip s z x,smul_smul,add_assoc,← add_smul]
  have t : s.star c = s.η*s.σ c := rfl
  rw [t]
  congr 2
  ring

theorem fixed_ratio {c : K} (e : s.η * s.σ c = c) :
    s.star (s.η/c) = s.η/c := by
  change s.η * s.σ (s.η/c) = _
  rw [map_div₀,←mul_div_assoc,s.norm]
  conv_rhs => rhs; rw [←e]
  rw [←mul_div_mul_left (1:K) (s.σ c) s.eta_ne,mul_one]

theorem isotropic (o : ¬s.Skew) {c : K} (e : (adjoint s I).allowed z c)
    (a : ∀ x, g x = (adjoint s I).change z c x) (h : s.form z z = 0) :
    g ∈ elementaryGroup s I := by
  have t : s.η * s.σ c = c := by
    have m : s.form z z = c + -s.η * s.σ c := e.2
    rw [h,neg_mul,←sub_eq_add_neg,eq_comm,sub_eq_zero] at m
    exact m.symm
  obtain ⟨u,d⟩ := s.traced (fixed_ratio t) (fun y => (o y).elim)
  have n : Null s z := ⟨h,fun y => (o y).elim⟩
  have p := (show Flat s z z from ⟨n,n,h⟩).right u
  have f : g = p.aut := by
    apply LinearEquiv.ext
    intro x
    rw [a,p.eval,proportional,d]
    change x - (s.form x z/c) • z = _
    rw [flip s z x,neg_mul,neg_div,neg_smul,sub_neg_eq_add,←mul_div_assoc,mul_comm s.η]
  rw [f]
  exact p.basic

theorem alternating [Finite K] (s : Shape K) (o : ¬s.Skew)
    (h : ∀ z : V I K, s.form z z = 0) :
    full s I = elementaryGroup s I := by
  refine le_antisymm ?_ (basic s I)
  rw [rank_one o]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨z,c,e,a⟩
  exact isotropic o e a (h z)

end QIso.Hyperbolic

