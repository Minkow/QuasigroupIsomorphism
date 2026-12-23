import Quasigroup.PrimeCutsActive

/-! One exponent for the original board, the faithful action and all relevant primes. Only the original matrix volume pays for the length of the prime list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))

open Shifts
def scale (L H : ℕ) := H+L+2

theorem initial_weight (T : Board G) {H : ℕ}
    (v : volume D ≤ 2^(L*d)) (dp : 0 < d) (deg : T.degree ≤ 2^(H*d)) :
    T.weight ((primes (live D)).card*2^(H*d)) ≤ 2^(scale L H*d) := by
  have h : 1 ≤ 2^(H*d) := Nat.pow_pos (by decide)
  have t : L*d+3 ≤ 2^(L*d+2) := by
    have u := Nat.lt_two_pow_self (n := L*d+2)
    omega
  calc
    _ ≤ 2^(H*d)+2^(H*d)+(L*d+1)*2^(H*d) :=
      Nat.add_le_add (Nat.add_le_add h deg) (Nat.mul_le_mul_right _ (paid D v))
    _ = (L*d+3)*2^(H*d) := by ring
    _ ≤ 2^(L*d+2)*2^(H*d) := Nat.mul_le_mul_right _ t
    _ ≤ 2^(scale L H*d) := by
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold scale
      rw [Nat.add_mul,Nat.add_mul]
      omega

end QIso.PrimeCuts

