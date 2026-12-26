import Supplement.LinearPair.Cycle

/-!
# Scaling by a diagonal on a disjoint coordinate

This variant will be used inside the hyperbolic block of a form group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearPair
open Matrix Subgroup BlockTest Steinberg
open BlockTest.Standard
attribute [local instance] naturalAction
universe u
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {s t : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
  {g : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

open Finset

theorem scale (h : 5 ≤ Fintype.card N) (a : Kˣ) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers a)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (m : (std K h).torus il a ∈ H)
    (b : K) (nz : b ≠ 0) (x : move K ij b ∈ H) : ∀ c : K, move K ij c ∈ H := by
  intro c
  by_cases z : c = 0
  · rw [z,zero]
    exact H.one_mem
  let t := Units.mk0 (c/b) (div_ne_zero z nz)
  obtain ⟨n,e⟩ := Submonoid.mem_powers_iff _ _ |>.mp (gen t)
  have m' : (std K h).torus il t ∈ H := by
    rw [←e,torus_pow h]
    exact H.pow_mem m n
  have v := advance h ((std K h).torus_weight il t) m' ij x
  simpa only [scalars,ite_true,if_neg ij.symm,if_neg jl,Equiv.refl_apply,Units.val_one,
    div_one,t,Units.val_mk0,div_mul_cancel₀ _ nz] using v

end QIso.Supplement.LinearPair
