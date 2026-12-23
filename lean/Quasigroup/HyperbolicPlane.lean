import Quasigroup.HyperbolicNatural
import Mathlib.Tactic.LinearCombination

/-! Outside the rank hypothesis. In a single orthogonal hyperbolic plane every elementary move is trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
namespace Small
abbrev F (K : Type*) := V (Fin 2) K
abbrev T (K : Type*) [Field K] := Aut (Fin 2) K
local notation "q" => quadraticShape K
local notation "a₀" => pos K (0 : Fin 2)
local notation "b₀" => neg K (0 : Fin 2)
local notation "a₁" => pos K (1 : Fin 2)
local notation "b₁" => neg K (1 : Fin 2)

theorem polar_two (x y : F K) :
    (q).form x y = x.1 0*y.2 0 + x.1 1*y.2 1 + (x.2 0*y.1 0 + x.2 1*y.1 1) := by
  change x.1 ⬝ᵥ y.2 - -1 * (x.2 ⬝ᵥ y.1) = _
  rw [neg_one_mul,sub_neg_eq_add]
  simp only [dotProduct,Fin.sum_univ_two]

theorem first_zero {x : F K} (m : Free q [a₀,b₀] x) : x.1 0 = 0 ∧ x.2 0 = 0 := by
  have t := m b₀ (by simp)
  have h := symm (m a₀ (by simp))
  rw [neg_read] at t
  rw [pos_read] at h
  exact ⟨t,h⟩

theorem remainder {x y : F K} (p : Flat q x y) (m : Free q [a₀,b₀] x)
    (n : Free q [a₀,b₀] y) : p.aut = 1 := by
  obtain ⟨i,j⟩ := first_zero m
  obtain ⟨k,l⟩ := first_zero n
  have s := p.fst.quad (quadratic_skew _)
  have t := p.perp
  rw [singular,dotProduct,Fin.sum_univ_two,i,zero_mul,zero_add] at s
  rw [polar_two,i,j,zero_mul,zero_mul,zero_add,zero_add] at t
  have r : x.1 1*y.2 1 = 0 ∧ x.2 1*y.1 1 = 0 := by
    rcases mul_eq_zero.mp s with u|u
    · rw [u,zero_mul,zero_add] at t
      exact ⟨by rw [u,zero_mul],t⟩
    rw [u,zero_mul,add_zero] at t
    exact ⟨t,by rw [u,zero_mul]⟩
  apply LinearEquiv.ext
  intro z
  change z + (q).form x z • y + (-(q).form z y) • x = z
  rw [polar_two,polar_two,i,j,k,l]
  have both (d : Fin 2) : d = 0 ∨ d = 1 := by omega
  ext d <;> rcases both d with rfl | rfl <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,i,j,k,l,zero_mul,mul_zero,zero_add,add_zero]
  · linear_combination (z.1 1) * r.2 - (z.1 1) * r.1
  · linear_combination (z.2 1) * r.1 - (z.2 1) * r.2

theorem empty :
    group q [a₀,b₀] = ⊥ := by
  apply bot_unique
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,_,m,n,p,rfl⟩
  exact Subgroup.mem_bot.mpr (remainder p m n)

end Small

end QIso.Hyperbolic

