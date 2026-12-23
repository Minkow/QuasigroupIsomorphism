import Quasigroup.BlockPolynomial
import Mathlib.RingTheory.Trace.Basic

/-! The coefficient on one simple component after restriction of
scalars. Matrix units and the field trace prove the separating
property without any condition on either of the dimensions mod p. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v
variable {p : ℕ} [Fact p.Prime] {ι : Type u}

universe w
variable {K : Type v} [Field K] [Algebra (ZMod p) K]
    {δ : Type w} [Fintype δ] [DecidableEq δ]
    (b : Module.Basis δ (ZMod p) K)

def restricted (M : Matrix ι ι K) : Matrix (ι × δ) (ι × δ) (ZMod p) :=
  Matrix.of fun i j => Algebra.leftMulMatrix b (M i.1 j.1) i.2 j.2

theorem vanishes : restricted b (0 : Matrix ι ι K) = 0 := by
  ext i j
  simp [restricted]

variable [Fintype ι]

theorem scalar_trace (M : Matrix ι ι K) :
    (restricted b M).trace = Algebra.trace (ZMod p) K M.trace := by
  rw [Matrix.trace,Matrix.trace,Fintype.sum_prod_type,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Algebra.trace_eq_matrix_trace b]
  rfl

variable [DecidableEq ι]

def factor (M : Matrix ι ι K) := (restricted b M).charpolyRev

theorem factor_one (M : Matrix ι ι K) : (factor b M).coeff 0 = 1 := by
  rw [factor,coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]

theorem factor_linear (M : Matrix ι ι K) :
    (factor b M).coeff 1 = - Algebra.trace (ZMod p) K M.trace := by
  rw [factor,Matrix.coeff_charpolyRev_eq_neg_trace,scalar_trace]

theorem factor_zero : factor b (0 : Matrix ι ι K) = 1 := by
  rw [factor,vanishes,Matrix.charpolyRev,Matrix.map_zero _ Polynomial.C_0,
    smul_zero,sub_zero,Matrix.det_one]

theorem separate [FiniteDimensional (ZMod p) K] [Algebra.IsSeparable (ZMod p) K]
    (M : Matrix ι ι K)
    (h : ∀ N, Algebra.trace (ZMod p) K (M*N).trace = 0) : M = 0 := by
  apply Matrix.ext
  intro i j
  apply traceForm_nondegenerate (ZMod p) K
  intro y
  have z := h (Matrix.single j i y)
  rw [Matrix.trace_mul_single] at z
  exact z

end QIso.Multiplicity
