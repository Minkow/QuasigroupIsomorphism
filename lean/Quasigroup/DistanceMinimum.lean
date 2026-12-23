import Quasigroup.DistanceCover
import Quasigroup.DistanceProduct

/-! A support bound for functions of bounded additive degree over a prime field. No independence of the directional derivatives is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable [Fact p.Prime]
variable [Fintype X] (F : X → ZMod p)

omit [Fact p.Prime] [Fintype X] in
theorem reduce (u : Degree (m+n) f) (h : X) : Degree m ((fwdDiff h)^[n] f) := by
  induction n generalizing f with
  | zero => exact u
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (u h)

variable [Module (ZMod p) X]

theorem minimum (u : Degree (m*(p-1)) F) (v : ∃ x, F x ≠ 0) :
    Fintype.card X ≤ p^m*(nz F).card := by
  induction m generalizing F with
  | zero =>
    obtain ⟨x,a⟩ := v
    rw [zero_mul] at u
    have y : nz F = univ := by
      ext z
      rw [member,u.zero z x]
      simp [a]
    rw [y,card_univ,pow_zero,one_mul]
  | succ m ih =>
    have y := (Fact.out : p.Prime).pos
    by_cases t : ∃ h x, line F h x ≠ 0
    · obtain ⟨h,a⟩ := t
      rw [Nat.succ_mul] at u
      have b : Degree (m*(p-1)) (line F h) := by
        rw [line_eq]
        exact reduce u h
      exact (ih (line F h) b a).trans (by
        rw [pow_succ,mul_assoc]
        exact Nat.mul_le_mul_left _ (support F h))
    push Not at t
    obtain ⟨x,a⟩ := v
    exact (flat F a (fun h => t h x)).trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))

end QIso.Distance

