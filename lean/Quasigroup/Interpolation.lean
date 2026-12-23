import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! Interpolation of distinct Frobenius twists in the linear flag lemma.
Coefficients may lie over an extension of the parameter field. -/
namespace QIso.Tensor
open Finset Polynomial
variable {K V I D : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Fintype D]

theorem interpolate (U : Submodule K V) {a : D → K} (ha : Function.Injective a)
    {e : I → ℕ} (he : Function.Injective e) (hdeg : ∀ i, e i < Fintype.card D)
    (v : I → V) (h : ∀ d, (∑ i, a d ^ e i • v i) ∈ U) (i : I) : v i ∈ U := by
  classical
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let ψ := φ.comp U.mkQ
  let f : K[X] := ∑ i, C (ψ (v i)) * X ^ e i
  have hn : f.natDegree < Fintype.card D := by
    have h0 := hdeg i
    have hx : f.natDegree ≤ Fintype.card D - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (hdeg j))
    omega
  have hz (d : D) : f.eval (a d) = 0 := by
    have hw : ψ (∑ i, a d ^ e i • v i) = 0 := by
      change φ (Submodule.Quotient.mk _) = _
      rw [(Submodule.Quotient.mk_eq_zero U).mpr (h d),map_zero]
    simp only [map_sum,map_smul,smul_eq_mul] at hw
    simp only [f,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    simpa only [mul_comm] using hw
  have heq := eq_zero_of_natDegree_lt_card_of_eval_eq_zero f ha hz hn
  have hc := congrArg (fun p : K[X] => p.coeff (e i)) heq
  simp only [f,finset_sum_coeff,coeff_C_mul_X_pow,he.eq_iff,coeff_zero] at hc
  simpa using hc

theorem exponents {p i j f : ℕ} (hp : 1 < p) (hi : i < j) (hj : j < f) :
    0 < p^i ∧ p^i < p^j ∧ p^j < p^i+p^j ∧ p^i+p^j < p^f := by
  have h1 : 0 < p^i := pow_pos (by omega) _
  have h2 := Nat.pow_lt_pow_right hp hi
  have h3 : p^j+p^j ≤ p^(j+1) := by
    rw [pow_succ,← mul_two]
    exact Nat.mul_le_mul_left _ hp
  have h4 : p^(j+1) ≤ p^f := Nat.pow_le_pow_right (show 0 < p by omega) hj
  omega

/-- The evaluation algebra contains each of the four coefficients. This
includes the two one-sided operations even if the characteristic is two. -/
theorem twisted (U : Submodule K V) {a : D → K} (ha : Function.Injective a)
    {p i j f : ℕ} (hp : 1 < p) (hi : i < j) (hj : j < f) (hd : Fintype.card D = p^f)
    (u v w z : V)
    (h : ∀ d, u + a d ^ (p^i) • v + a d ^ (p^j) • w + a d ^ (p^i+p^j) • z ∈ U) :
    u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ z ∈ U := by
  let e (t : Bool × Bool) := (if t.1 then p^i else 0) + (if t.2 then p^j else 0)
  let c (t : Bool × Bool) := if t.1 then (if t.2 then z else v) else (if t.2 then w else u)
  obtain ⟨h1,h2,h3,h4⟩ := exponents hp hi hj
  have he : Function.Injective e := by
    rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> simp [e] <;> omega
  have hdg : ∀ t, e t < Fintype.card D := by
    rintro ⟨_|_,_|_⟩ <;> simp [e,hd] <;> omega
  have hh (d : D) : (∑ t, a d ^ e t • c t) ∈ U := by
    convert h d using 1
    simp [Fintype.sum_prod_type,e,c]
    abel
  have hw := interpolate U ha he hdg c hh
  exact ⟨hw (false,false),hw (true,false),hw (false,true),hw (true,true)⟩

end QIso.Tensor
