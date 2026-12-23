import Quasigroup.SteinbergTurn

/-! The rank-two calculation for units whose sum is one. It uses only exact root addition in the extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}

theorem Cover.sum (ij : i ≠ j) (s t : Kˣ) (h : (s:K)+t=1) :
    E.turn ij s * E.root ij (-1) * E.turn ij t =
      E.root ij ((s:K)^2) * E.turn ij (s*t) * E.root ij ((t:K)^2) := by
  have e : (s:K)+ -1+t = 0 := by linear_combination h
  have m : (s:K)^2 + s*t = s := by linear_combination (s:K)*h
  have n : (s:K)*t + (t:K)^2 = t := by linear_combination (t:K)*h
  have u : -(s:K)⁻¹ + -(t:K)⁻¹ = -((s:K)*t)⁻¹ := by
    field_simp
    linear_combination -h
  simp only [turn,Units.val_mul,mul_assoc]
  rw [←mul_assoc (E.root ij s) (E.root ij (-1)),←E.add,
    ←mul_assoc (E.root ij ((s:K)+ -1)) (E.root ij t),←E.add,e,E.zero,one_mul,
    ←mul_assoc (E.root ij.symm _),←E.add,u,←mul_assoc (E.root ij ((s:K)^2)),
    ←E.add,m,←E.add ij ((s:K)*t),n]

end QIso.Steinberg

