import Quasigroup.SteinbergAddition
import Quasigroup.SteinbergFlip

/-! The Steinberg relation on the torus follows directly from the two root groups and the signed interchange. All identities are in the covering group. -/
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

theorem Cover.flip_back (ij : i ≠ j) (t : Kˣ) :
    E.root ij ((t:K)^2) * E.turn ij t = E.turn ij t * E.root ij.symm (-1) := by
  have h := E.flip_one ij (-t)
  rw [←E.turn_inv,Units.val_neg,neg_sq,inv_mul_eq_iff_eq_mul,
    ←mul_assoc,eq_mul_inv_iff_mul_eq] at h
  exact h

theorem Cover.squeeze (ij : i ≠ j) :
    E.root ij.symm (-1) * E.turn ij (-1) * E.root ij.symm (-1) = E.root ij (-1) := by
  rw [E.braid,Units.val_neg,Units.val_one,inv_neg,inv_one,neg_neg,←mul_assoc,
    ←mul_assoc,←E.add,neg_add_cancel,E.zero,one_mul,mul_assoc,
    ←E.add,add_neg_cancel,E.zero,mul_one]

theorem Cover.relation (ij : i ≠ j) (s t : Kˣ) (h : (s:K)+t=1) :
    E.torus ij (s*t) = E.torus ij s * E.torus ij t := by
  have r : E.turn ij (s*t) = E.turn ij s * E.turn ij (-1) * E.turn ij t := by
    apply mul_left_cancel (a := E.root ij ((s:K)^2))
    apply mul_right_cancel (b := E.root ij ((t:K)^2))
    rw [←E.sum ij s t h,←mul_assoc,←mul_assoc,E.flip_back,
      mul_assoc _ (E.turn ij t),E.flip_one]
    simp only [mul_assoc]
    rw [←mul_assoc (E.turn ij (-1)),←mul_assoc (E.root ij.symm (-1)),
      ←mul_assoc (E.root ij.symm (-1)),E.squeeze]
  rw [torus,r,torus,torus,mul_assoc _ (E.turn ij t)]

end QIso.Steinberg

