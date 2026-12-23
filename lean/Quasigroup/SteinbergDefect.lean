import Quasigroup.SteinbergRelation

/-! Two diagonal elements with just one common coordinate measure exactly the failure of the chosen lifts to multiply. No choice of section of the diagonal torus is assumed. -/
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

theorem Cover.torus_scale (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s t : Kˣ) :
    MulAut.conj (E.torus ik s) (E.turn ij t) = E.turn ij (s*t) := by
  simpa [scalars,ij.symm,jk] using (E.torus_weight ik s).turn ij t

theorem Cover.defect (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s t : Kˣ) :
    ⁅E.torus ik s,E.torus ij t⁆ * E.torus ij t * E.torus ij s = E.torus ij (s*t) := by
  calc
    _ = MulAut.conj (E.torus ik s) (E.torus ij t) * E.torus ij s := by
      simp [commutatorElement_def,mul_assoc]
    _ = _ := by
      rw [show E.torus ij t = E.turn ij t * E.turn ij (-1) from rfl,map_mul,E.torus_scale ij ik jk,E.torus_scale ij ik jk,
        mul_neg_one,←E.turn_inv]
      change _ * (E.turn ij s * E.turn ij (-1)) = E.turn ij (s*t) * E.turn ij (-1)
      rw [mul_assoc,inv_mul_cancel_left]

theorem Cover.diag_product (ij : i ≠ j) (s t : Kˣ) :
    E.π (E.torus ij (s*t)) = E.π (E.torus ij s * E.torus ij t) := by
  rw [map_mul]
  apply Special.columns
  intro k
  rw [MulAction.mul_smul]
  funext l
  have e (a : Kˣ) (v : N → K) : (E.π (E.torus ij a) • v) l = scalars i j a l * v l :=
    E.torus_weight ij a v l
  rw [e,e,e]
  by_cases h : l = i
  · simp [scalars,h,mul_assoc]
  by_cases b : l = j
  · simp [scalars,b,ij.symm,mul_assoc,mul_left_comm]
  simp [scalars,h,b]

theorem Cover.diag_central (ij : i ≠ j) (kl : k ≠ l) (s t : Kˣ) (g : G) :
    Commute g ⁅E.torus ij s,E.torus kl t⁆ := by
  apply Subgroup.mem_center_iff.mp
  apply central_iff.mp E.central
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  apply Special.columns
  intro r
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext z
  have e (ij : i ≠ j) (a : Kˣ) (v : N → K) :
      (E.π (E.torus ij a) • v) z = scalars i j a z * v z := E.torus_weight ij a v z
  have f (a : Kˣ) (v : N → K) :
      (E.π (E.torus kl a) • v) z = scalars k l a z * v z := E.torus_weight kl a v z
  rw [e,f,f,e,mul_left_comm]

end QIso.Steinberg

