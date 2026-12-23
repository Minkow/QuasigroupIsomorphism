import Quasigroup.ScoreIndicator

/-! Orthogonality on each cyclic subgroup computes the integer weight. In the Fourier proof the same weight is a sum of the primitive characters. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate

def units (n : ℕ) [NeZero n] := univ.filter (fun u : ZMod n => IsUnit u)

theorem unit_mem (u : ZMod n) : u ∈ units n ↔ IsUnit u := by simp [units]

theorem one : (1 : ZMod n) ∈ units n := (unit_mem _).mpr isUnit_one

theorem units_le (n : ℕ) [NeZero n] : (units n).card ≤ n :=
  (card_le_univ _).trans_eq (ZMod.card n)

def character (t : ZMod n) (S : Finset ℕ) : Dual (kernel n S) :=
  (primitive n).compAddMonoidHom
    (AddMonoidHom.mk' (fun u : kernel n S => u.val*t) (fun _ _ => add_mul _ _ _))

theorem piece_sum (t : ZMod n) (S : Finset ℕ) :
    (piece t S : ℂ) = ∑ u : kernel n S, primitive n (u.val*t) := by
  change _ = ∑ u, character t S u
  have e : (∀ u : kernel n S, u.val*t = 0) ↔ character t S = 0 := by
    constructor
    · intro h
      ext u
      exact (primitive_faithful _).mpr (h u)
    exact fun h u => (primitive_faithful _).mp (congrArg (fun ξ : Dual (kernel n S) => ξ u) h)
  unfold piece
  split
  next h => rw [e.mp h]; simp
  next h =>
    rw [AddChar.sum_eq_zero_iff_ne_zero.mpr (mt e.mpr h),Int.cast_zero]

theorem identity (t : ZMod n) :
    (weight t : ℂ) = ∑ u ∈ units n, primitive n (u*t) := by
  rw [weight,units,sum_filter]
  have f (u : ZMod n) : (if IsUnit u then primitive n (u*t) else 0) =
      (∑ S ∈ n.primeFactors.powerset,
        (-1:ℂ)^S.card * (if u ∈ kernel n S then primitive n (u*t) else 0)) := by
    have v := congrArg (fun x : ℂ => x * primitive n (u*t)) (expand u)
    simpa only [sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] using v
  simp_rw [f]
  rw [sum_comm (s := univ),Int.cast_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum,← sum_filter,sum_subtype _ (fun x => mem_filter.trans
    (and_iff_right (mem_univ x))),Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,piece_sum]

end QIso.Fourier.Score

