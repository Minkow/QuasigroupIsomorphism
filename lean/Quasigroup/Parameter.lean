import Quasigroup.LevelIdeal

/-! Coefficients commute with arbitrary base change and scaling.
The scaling parameter may itself be a polynomial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

variable {S : Type*} [CommRing S] (e : F →+* S) (c : S)

def changeVar : F[X] →+* S[X] :=
  eval₂RingHom (C.comp e) (C c * X)

theorem change_C (x : F) : changeVar e c (C x) = C (e x) := by
  change eval₂ _ _ _ = _
  rw [eval₂_C]
  rfl

theorem change_X : changeVar e c X = C c * X := by
  change eval₂ _ _ _ = _
  rw [eval₂_X]

theorem change_coeff (f : F[X]) (d : ℕ) :
    (changeVar e c f).coeff d = e (f.coeff d) * c^d := by
  induction f using Polynomial.induction_on' with
  | add f g ih jh => rw [map_add,coeff_add,ih,jh,coeff_add,map_add,add_mul]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,change_C,map_pow,change_X,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

theorem change_det (M : Matrix ν ν F) :
    changeVar e c M.charpolyRev =
      (Matrix.scalar ν c * e.mapMatrix M).charpolyRev := by
  rw [Matrix.charpolyRev,Matrix.charpolyRev,RingHom.map_det,map_sub,map_one]
  congr 2
  ext i j : 1
  simp only [Matrix.diagonal_mul,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.scalar_apply,change_X,change_C,map_mul]
  ring

theorem homogeneous (M : Matrix ν ν F) (d : ℕ) :
    (Matrix.scalar ν c * e.mapMatrix M).charpolyRev.coeff d =
    e (M.charpolyRev.coeff d) * c^d := by
  rw [← change_det,change_coeff]

end QIso.DirectRadical
