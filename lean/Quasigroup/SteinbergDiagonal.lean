import Quasigroup.SteinbergDefect
import Quasigroup.SteinbergSymbol

/-! The two off-axis commutators form a Steinberg symbol. Its vanishing gives the torus multiplication law in the covering group. -/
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

theorem distribute_right (q : Commute y ⁅z,x⁆) : ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  rw [←commutatorElement_inv,distribute q,_root_.mul_inv_rev,commutatorElement_inv,
    commutatorElement_inv]

def Cover.symbol (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Symbol K G where
  value s t := ⁅E.torus ik s,E.torus ij t⁆
  left s t r := by
    rw [same_left E.central (E.diag_product ik s t),
      distribute (E.diag_central ik ij t r _),(E.diag_central ik ij s r _).eq]
  right s t r := by
    rw [same_right E.central (E.diag_product ij t r),
      distribute_right (E.diag_central ij ik r s _)]
  sum s t h := by
    have e := E.defect ij ik jk s t
    rw [mul_comm s t,E.relation ij t s ((add_comm _ _).trans h)] at e
    exact mul_right_cancel ((mul_right_cancel e).trans (one_mul _).symm)

variable [Finite K]

theorem Cover.torus_mul (ij : i ≠ j) (s t : Kˣ) :
    E.torus ij (s*t) = E.torus ij s * E.torus ij t := by
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 E.room i j i j
  have b : ⁅E.torus ki.symm t,E.torus ij s⁆ = 1 :=
    (E.symbol ij ki.symm kj.symm).trivial t s
  have h := E.defect ij ki.symm kj.symm t s
  rw [b,one_mul,mul_comm t s] at h
  exact h.symm

theorem Cover.torus_inv (ij : i ≠ j) (s : Kˣ) :
    (E.torus ij s)⁻¹ = E.torus ij s⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [←E.torus_mul,mul_inv_cancel,E.identity]

theorem Cover.pair (ij : i ≠ j) (s t : Kˣ) :
    E.turn ij s * E.turn ij t = E.torus ij (s/(-t)) := by
  rw [div_eq_mul_inv,E.torus_mul,←E.torus_inv,torus,torus,_root_.mul_inv_rev,
    ←mul_assoc,mul_inv_cancel_right,E.turn_inv,neg_neg]

end QIso.Steinberg

