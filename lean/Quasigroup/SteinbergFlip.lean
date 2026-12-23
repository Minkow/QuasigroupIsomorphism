import Quasigroup.SteinbergTurn

/-! Conjugation of lifted interchanges and an exact braid identity on each pair of indices. -/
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

theorem Weights.turn {E : Cover N K G} (h : Weights E x σ f)
    (ij : i ≠ j) (t : Kˣ) :
    MulAut.conj x (E.turn ij t) = E.turn (σ.injective.ne ij) (f i*t/f j) := by
  simp only [Cover.turn,map_mul,h.lift,Units.val_div_eq_div_val,Units.val_mul]
  have z : (f j:K)*(-(t:K)⁻¹)/(f i:K) = -((f i:K)*t/(f j:K))⁻¹ := by
    field_simp
  rw [z]

theorem Cover.flip (ij : i ≠ j) (t : Kˣ) (a : K) :
    MulAut.conj (E.turn ij t) (E.root ij a) =
      E.root ij.symm (-a/(t:K)^2) := by
  have q := (E.turn_weight ij t).lift ij a
  simp [signs,ij.symm] at q
  rw [MulAut.conj_apply,q]
  congr 1
  field_simp

theorem Cover.flip_one (ij : i ≠ j) (t : Kˣ) :
    E.turn ij t * E.root ij ((t:K)^2) = E.root ij.symm (-1) * E.turn ij t := by
  have h := E.flip ij t ((t:K)^2)
  rw [MulAut.conj_apply,neg_div,div_self (pow_ne_zero _ t.ne_zero)] at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem Cover.braid (ij : i ≠ j) (t : Kˣ) :
    E.turn ij t = E.root ij.symm (-(t:K)⁻¹) * E.root ij t * E.root ij.symm (-(t:K)⁻¹) := by
  have h := E.flip ij t (t:K)
  rw [show -(t:K)/(t:K)^2 = -(t:K)⁻¹ by field_simp,MulAut.conj_apply] at h
  have e := mul_inv_eq_iff_eq_mul.mp h
  apply mul_right_cancel (b := E.root ij (t:K))
  rw [e,turn]
  simp only [mul_assoc]

end QIso.Steinberg

