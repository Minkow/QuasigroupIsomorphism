import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Determinants of polynomial matrices over a representation of a
possibly noncommutative algebra. The indeterminate is central.
Truncation takes place only in the commutative coefficient ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

def evaluate : R[X] →+* Matrix ν ν F[X] :=
  eval₂RingHom' ((C (R := F)).mapMatrix.comp ρ) (Matrix.scalar ν X)
    (fun _ => (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm)

theorem variable_eq : evaluate ρ X = Matrix.scalar ν X := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

theorem constant_eq (a : R) : evaluate ρ (C a) = C.mapMatrix (ρ a) := by
  change eval₂ _ _ (C a) = _
  rw [eval₂_C]
  rfl

def det (f : R[X]) : F[X] := (evaluate ρ f).det

theorem product (f g : R[X]) : det ρ (f*g) = det ρ f * det ρ g := by
  rw [det,map_mul,Matrix.det_mul]
  rfl

def factor (n : ℕ) (a : R) : R[X] := 1-X^n*C a

theorem linear (a : R) : det ρ (factor 1 a) = (ρ a).charpolyRev := by
  rw [det,factor,pow_one,map_sub,map_one,map_mul,variable_eq,constant_eq,
    Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
  rfl

theorem dilated (n : ℕ) (a : R) :
    det ρ (factor n a) = expand F n (ρ a).charpolyRev := by
  rw [det,factor,map_sub,map_one,map_mul,map_pow,variable_eq,constant_eq,← map_pow,
    Matrix.charpolyRev]
  let e := (expand F n).toRingHom
  change _ = e (Matrix.det _)
  rw [RingHom.map_det,map_sub,map_one,Matrix.smul_eq_diagonal_mul,map_mul]
  congr 2
  · ext i j : 1
    by_cases h : i = j <;>
      simp [Matrix.scalar_apply,h,e]

def modX (F : Type v) [CommRing F] (s : ℕ) : Ideal F[X] := Ideal.span {X^s}

def cut (F : Type v) [CommRing F] (s : ℕ) := Ideal.Quotient.mk (modX F s)

theorem equal_iff (s : ℕ) (f g : F[X]) :
    cut F s f = cut F s g ↔ X^s ∣ f-g :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem negligible (s : ℕ) (f g : R[X]) :
    cut F s (det ρ (f + X^s*g)) = cut F s (det ρ f) := by
  have z : cut F s (X^s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have t : (cut F s).mapMatrix (evaluate ρ (X^s)) = 0 := by
    rw [map_pow,variable_eq,← map_pow]
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.scalar_apply,h,z]
  rw [det,det,RingHom.map_det,RingHom.map_det,map_add,map_add,map_mul,map_mul,t,zero_mul,add_zero]

end QIso.DirectRadical
