import Quasigroup.PrimeCutsWeight

/-! The list of possible primes for the abelian layers can be much longer than the list defining the support modulus. Only the former is charged here. -/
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

open Shifts

theorem cardinality (x : ℕ) (positive : 0 < x) (v : x ≤ 2^q) : x.primeFactors.card ≤ q := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [←Finset.prod_const]
  exact (Finset.prod_le_prod' (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)).trans
    ((Nat.le_of_dvd positive (Nat.prod_primeFactors_dvd x)).trans v)

theorem order_weight [Finite G] (P : Parameters c d z L A) (size : Nat.card G ≤ 2^(A*d^2))
    (T : Board G) {H : ℕ} (t : T.degree ≤ 2^(H*d)) :
    T.weight ((Nat.card G).primeFactors.card*2^(H*d)) ≤ 2^(scale L H*d) := by
  have g := P.rank
  have k : costLog (A*d^2) ≤ d :=
    (show costLog (A*d^2) ≤ 16*costLog (A*d^2)+43 by omega).trans
      ((Nat.le_mul_of_pos_right _ P.positive).trans g)
  have u : A*d^2 < 2^d := lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) k)
  have r := cardinality _ Nat.card_pos size
  have dp := P.size.trans_le P.small
  have h : 1 ≤ 2^(H*d) := Nat.pow_pos (by decide)
  have m : (Nat.card G).primeFactors.card+2 ≤ 2^(d+1) := by
    rw [pow_succ]
    omega
  calc
    _ ≤ 2^(H*d)+2^(H*d)+(Nat.card G).primeFactors.card*2^(H*d) :=
      Nat.add_le_add_right (Nat.add_le_add h t) _
    _ = ((Nat.card G).primeFactors.card+2)*2^(H*d) := by ring
    _ ≤ 2^(d+1)*2^(H*d) := Nat.mul_le_mul_right _ m
    _ ≤ 2^(scale L H*d) := by
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold scale
      rw [Nat.add_mul,Nat.add_mul]
      omega

end QIso.PrimeCuts

