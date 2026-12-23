import Quasigroup.GroundRoots

/-! An additive trace separates any two distinct ground-field
roots, already when tested on a basis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]
variable [Finite K] {F : Type v} [Field F] [Algebra F K]

def slice (f : K[X]) (a : K) (c : F) :=
  EuclideanDomain.gcd f
    ((∑ i ∈ Finset.range (finrank F K), power f (C a * X) (Nat.card F ^ i)) - C (algebraMap F K c))

theorem slice_inside {f : K[X]} (hf : inside f) (a : K) (c : F) : inside (slice f a c) :=
  (EuclideanDomain.gcd_dvd_left _ _).trans hf

theorem slice_root (f : K[X]) (a x : K) (c : F) :
    (slice f a c).IsRoot x ↔ f.IsRoot x ∧ Algebra.trace F K (a*x) = c := by
  rw [slice,isRoot_gcd_iff_isRoot_left_right]
  apply and_congr_right
  intro h
  rw [IsRoot,eval_sub,sub_eq_zero,eval_C,eval_finset_sum,
    ← (algebraMap F K).injective.eq_iff,FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [value h,eval_mul,eval_C,eval_X]

theorem separate [Algebra.IsSeparable F K] {ι : Type w} (b : Basis ι F K)
    (x y : K) (h : ∀ i, Algebra.trace F K (b i*x) = Algebra.trace F K (b i*y)) : x = y := by
  letI : FiniteDimensional F K := Module.Finite.of_finite
  let T := Algebra.traceForm F K
  have e : T x = T y := b.ext fun i => by
    rw [show T = Algebra.traceForm F K from rfl,Algebra.traceForm_apply,Algebra.traceForm_apply,
      mul_comm x,mul_comm y,h]
  apply sub_eq_zero.mp
  apply traceForm_nondegenerate F K
  intro a
  change T (x-y) a = 0
  rw [map_sub,e,sub_self]
  rfl

end QIso.FieldRoot
