import Quasigroup.ClusterUnion
import Quasigroup.NumberFinal

/-! Charge an entire collection of relation shapes, both orientations of all blocks, and the persistent basis guesses across all batches. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
open Filter
variable {T d p r b : ℕ} {η : ℝ}

def matrixBits (T : ℕ) := (2*T)^10
def prefixBits (T : ℕ) := (2*T)^20
def perBatch (T b r : ℕ) := 4*b^2*r*matrixBits T
def batches (T : ℕ) := T*(T+1)
def rankCut (d : ℕ) := ⌈(d:ℝ)^(0.52:ℝ)⌉₊
def cutoff (p d : ℕ) := p^(rankCut d)-1
def lengthCap (η : ℝ) := ⌈2/η⌉₊

theorem blocks_small (h : 2 ≤ T) (m : p ≤ 2^T) :
    2+2^((2*T)^5)*(2*T^2)*p^Cluster.Paper.width T ≤ 2^matrixBits T := by
  let e := (2*T)^5+2*T^2+T*Cluster.Paper.width T
  have a : 0 < T := by omega
  have z : 1 ≤ T^2 := Nat.pow_pos a
  have u := Nat.pow_le_pow_right a (by decide : 2 ≤ 5)
  have v := Nat.pow_le_pow_right a (by decide : 5 ≤ 10)
  have r : e+2 ≤ matrixBits T := by
    unfold e matrixBits Cluster.Paper.width
    rw [mul_pow,mul_pow,show T*(16*T^4)=16*T^5 by ring]
    omega
  have i : 2^((2*T)^5)*(2*T^2)*p^Cluster.Paper.width T ≤ 2^e := by
    unfold e
    rw [pow_add,pow_add,pow_mul 2 T]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_left m _)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) r)
  rw [pow_add]
  have g : 1 ≤ 2^e := Nat.pow_pos (by decide)
  omega

theorem prefix_budget (h : 2 ≤ T) (w : b ≤ T) (e : r ≤ 2*T) :
    batches T*perBatch T b r ≤ prefixBits T := by
  have y : batches T ≤ (2*T)^2 := by
    unfold batches
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have a : 4*b^2 ≤ (2*T)^2 := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
  calc
    _ ≤ (2*T)^2*((2*T)^2*(2*T)*matrixBits T) :=
      Nat.mul_le_mul y (Nat.mul_le_mul_right _ (Nat.mul_le_mul a e))
    _ = (2*T)^15 := by unfold matrixBits; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 15 ≤ 20)

theorem combinations (h : 2 ≤ T) (w : b ≤ T) (e : r ≤ 2*T)
    {M : ℕ} (u : M ≤ 2^matrixBits T) :
    ((M^r)^(4*b^2))^batches T ≤ 2^prefixBits T := by
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left u r) _) _).trans
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by unfold perBatch; apply le_of_eq; ring) (prefix_budget h w e)

end Paper
end QIso.Numbering

