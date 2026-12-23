import Quasigroup.PrimeCutsAllowance
import Quasigroup.PrimeCutsSeparation
import Quasigroup.PrimeCutsLinear

/-! A single explicit statement for the small-index restriction, the prime cores, field sizes, direct-product quotient and series length. The cost of the individual group and module operations is not part of the statement. -/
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

def recursion (L A z : ℕ) := 81*(L*z*(3*(allowance A z+1)^2)+1)^4

variable {D}

theorem layers (P : Parameters c d z L A)
    (E : ∀ i, (D i).Answer (rankCut d z))
    (cap : rankCut d z * Fintype.card (rows D E) ≤ L*d) :
    9^length D E (allowance A z) ≤ recursion L A z := by
  apply (work E).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.mul_le_mul (P.number cap) (classes _)) _

theorem explicit [Finite G] (facts : ClassicalFacts.{u,u,u} c) (law : Multipliers.{u})
    (P : Parameters c d z L A)
    (vol : volume D ≤ 2^(L*d)) (e : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(A*d^2)) :
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (joint (board D E)).index ≤ 2^(2*L*d^2/z) ∧
      Function.Surjective (map D E) ∧ IsSolvable (map D E).ker ∧
      (map D E).ker.map (joint (board D E)).subtype = kernel D ∧
      Fintype.card (rows D E) ≤ L*z ∧
      (∏ i, (D i).p ^ (∑ j, ((E i).A.T j).degree)) ≤ 2^(L*z) ∧
      (∏ i, (D i).p ^ (∑ j, ((E i).A.T j).degree * ((E i).U j).A.width)) ≤ 2^(L*d) ∧
      Nonempty (Series (map D E) (A*d^2) (length D E (allowance A z)) (primes D)) ∧
      9^length D E (allowance A z) ≤ recursion L A z := by
  obtain ⟨E,i,s,sol,k,n,f,t,h⟩ :=
    separate facts law vol e old size P.order P.high P.fit P.separation P.ratio
  exact ⟨E,i.trans (Nat.pow_le_pow_right (by decide) P.exponent_price),s,sol,k,P.number n,
    P.fields f,t,h,layers P E n⟩

end QIso.PrimeCuts

