import Quasigroup.PrimaryBudget
import Quasigroup.ScoreSieve

/-! The product of doubled-space sizes is the square of the cell count. Thus the sum of their prime-field dimensions is at most twice the cell bit bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)

open Module

variable [Finite X] {T : ℕ}

abbrev Space (i : Key n) (X : Type u) [AddCommGroup X] := Doubling.D (field i) (V i X)

def dimension (i : Key n) (X : Type u) [AddCommGroup X] := finrank (ZMod (field i)) (Space i X)

theorem power (i : Key n) :
    Nat.card (Space i X) = field i ^ dimension i X := by
  letI : Finite (Space i X) := Doubling.finiteD
  letI : FiniteDimensional (ZMod (field i)) (Space i X) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod (field i)),Nat.card_eq_fintype_card,ZMod.card]
  rfl

include sq

theorem keys (base : n ≤ 2^T) : Fintype.card (Key n) ≤ T := by
  letI : NeZero n := ⟨sq.ne_zero⟩
  have y := (Fourier.Score.terms n).trans base
  rw [card_powerset] at y
  rw [Fintype.card_coe]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp y

include kill

theorem dimensions (size : Nat.card X ≤ 2^m) :
    (∑ i : Key n, dimension i X) ≤ 2*m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum,mul_comm 2 m,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left size 2)
  rw [← volume sq kill]
  apply prod_le_prod'
  intro i _
  exact (Nat.pow_le_pow_left (prime i).two_le _).trans (power i (X := X)).ge

end QIso.Primary

