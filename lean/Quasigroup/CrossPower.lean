import Quasigroup.CrossTransfer

/-! In coprime characteristic a nonidentity periodic operator has
nonzero differences of every positive degree. A two-step calculation suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

theorem coprime_zero {N : Type*} [AddCommGroup N] (pl : Nat.Coprime p l)
    {y : N} (hp : p • y = 0) (hl : l • y = 0) : y = 0 := by
  have e := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hl)
  rw [pl.gcd_eq_one] at e
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp e

variable {E : Type w} [Ring E] {U X : E}

theorem progression (m : (U-1)*((U-1)*X) = 0) (n : ℕ) :
    U^n*X = X+n • ((U-1)*X) := by
  have e : U*((U-1)*X) = (U-1)*X := by rwa [sub_mul,one_mul,sub_eq_zero] at m
  induction n with
  | zero => simp
  | succ n ih =>
    have f (b : E) : U*(n • b) = n • (U*b) := by
      rw [nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,←Nat.cast_comm n U,mul_assoc]
    rw [pow_succ',mul_assoc,ih,mul_add,f,e,add_smul,one_smul,
      sub_mul,one_mul]
    abel

theorem no_drop (pl : Nat.Coprime p l) (tor : ∀ y : E, l • y = 0) (per : U^p = 1)
    (m : (U-1)*((U-1)*X) = 0) : (U-1)*X = 0 := by
  have e := progression m p
  rw [per,one_mul] at e
  exact coprime_zero pl (add_left_cancel (e.symm.trans (add_zero X).symm)) (tor _)

theorem persists (pl : Nat.Coprime p l) (tor : ∀ y : E, l • y = 0) (per : U^p = 1)
    (nz : U ≠ 1) (n : ℕ) : (U-1)^(n+1) ≠ 0 := by
  induction n with
  | zero => rwa [pow_one,sub_ne_zero]
  | succ n ih =>
    intro h
    rw [pow_succ',pow_succ' _ n] at h
    exact ih (by rw [pow_succ']; exact no_drop pl tor per h)

end QIso.Cross
