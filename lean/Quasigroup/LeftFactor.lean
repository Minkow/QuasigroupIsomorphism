import Quasigroup.PolynomialAction

/-! One exact algebraic correction. The error keeps its fixed
left factor in the noncommutative algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

theorem coefficient_X : constantCoeff (X : R[X]) = 0 := by rw [constantCoeff_apply]; simp
theorem coefficient_C (a : R) : constantCoeff (C a) = a := by rw [constantCoeff_apply]; simp

theorem initial (a b : R) : factor 1 a * factor 1 b =
    factor 1 (a+b) + X^2*C a*C b := by
  simp only [factor,pow_one,map_add,sub_mul,one_mul,mul_sub,mul_one,mul_add,mul_assoc]
  rw [← mul_assoc (C a) X,← X_mul (p := C a),pow_two]
  simp only [mul_assoc]
  abel

theorem peel (a : R) (f : R[X]) (unit : constantCoeff f = 1)
    {n : ℕ} (pos : 0 < n) (t : R[X]) :
    ∃ l : R[X], factor n (a * constantCoeff t) * (f + X^n * C a * t) =
        f + X^(n+1) * C a * l := by
  let w := f + X^n * C a * t
  have cw : constantCoeff w = 1 := by
    simp only [w,map_add,map_mul,map_pow,coefficient_X,zero_pow pos.ne',
      zero_mul,add_zero,unit]
  have dvd : X ∣ t - C (constantCoeff t) * w := by
    rw [X_dvd_iff,← constantCoeff_apply,map_sub,map_mul,coefficient_C,cw,mul_one,sub_self]
  obtain ⟨l,hl⟩ := dvd
  refine ⟨l,?_⟩
  calc
    _ = f + X^n * C a * (t - C (constantCoeff t) * w) := by
      rw [factor,map_mul,sub_mul,one_mul,mul_sub (X^n * C a),← add_sub_assoc]
      simp only [w,mul_assoc]
    _ = _ := by
      rw [hl,pow_succ,← mul_assoc (X^n * C a) X,mul_assoc (X^n) (C a),
        ← X_mul (p := C a),← mul_assoc]

end QIso.DirectRadical
