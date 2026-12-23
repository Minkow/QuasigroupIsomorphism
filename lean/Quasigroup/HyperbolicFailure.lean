import Quasigroup.HyperbolicTorus

/-! In orthogonal dimension four the pointwise stabilizer of a hyperbolic pair can contain a nontrivial diagonal invisible to the remaining roots. -/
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
local notation "q" => quadraticShape K
local notation "a₀" => pos K (0 : Fin 2)
local notation "b₀" => neg K (0 : Fin 2)
local notation "a₁" => pos K (1 : Fin 2)
local notation "b₁" => neg K (1 : Fin 2)

theorem flip_fix {x : F K} (a : (q).form x a₁ = 0) (b : (q).form x b₁ = 0) :
    (flip_one K)⁻¹ x = x := by
  have t := symm a
  rw [pos_read] at t
  rw [neg_read] at b
  have e : Zeros ({1} : Set (Fin 2)) x := by
    intro i m
    rw [Set.mem_singleton_iff] at m
    subst i
    exact ⟨b,t⟩
  exact e.stationary _

theorem torus_fix {x : F K} {d : T K} (e : Safe q d) {c : K}
    (a : d a₁ = c • a₁) (b : d b₁ = c⁻¹ • b₁)
    (i : (q).form x a₁ = 0) (j : (q).form x b₁ = 0) :
    (d * (flip_one K * d⁻¹ * (flip_one K)⁻¹)) x = x := by
  have r := e.form (d⁻¹ x) a₁
  have t := e.form (d⁻¹ x) b₁
  rw [cancel,a,scale',i,mul_zero] at r
  rw [cancel,b,scale',j,mul_zero] at t
  have h := flip_fix r.symm t.symm
  have f : flip_one K (d⁻¹ x) = d⁻¹ x := (congrArg (flip_one K) h.symm).trans (cancel _ _)
  change d (flip_one K (d⁻¹ ((flip_one K)⁻¹ x))) = x
  rw [flip_fix i j,f,cancel]

theorem torus_action {d : T K} {c : K} (m : c ≠ 0)
    (a : d a₁ = c • a₁) (b : d b₁ = c⁻¹ • b₁) :
    (d * (flip_one K * d⁻¹ * (flip_one K)⁻¹)) a₁ = c^2 • a₁ := by
  obtain ⟨_,u⟩ := flip_axes (K := K)
  have f : (flip_one K)⁻¹ a₁ = b₁ := by apply (flip_one K).injective; rw [cancel,u]
  have t : d⁻¹ b₁ = c • b₁ := by
    apply d.injective
    rw [cancel,map_smul,b,smul_smul,mul_inv_cancel₀ m,one_smul]
  change d (flip_one K (d⁻¹ ((flip_one K)⁻¹ a₁))) = _
  rw [f,t,map_smul,u,map_smul,a,smul_smul,pow_two]

end Small

end QIso.Hyperbolic

