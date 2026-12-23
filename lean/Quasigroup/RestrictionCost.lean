import Quasigroup.RestrictionSource

/-! Reserve for all descendants of a fixed source node. The bound uses only products of per-path fan-outs, including room for the node itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}

def Safe (T r m : ℕ) := m*(fan T+1)^r ≤ 2^prefixBits T

theorem current {m : ℕ} (b : Safe T r m) : m ≤ 2^prefixBits T :=
  (Nat.le_mul_of_pos_right m (Nat.pow_pos (Nat.succ_pos _))).trans b

theorem smaller {m l : ℕ} (a : Chart s)
    (h : Safe T s.length m) (b : l ≤ m*fan T) : Safe T a.domain.length l := by
  unfold Safe at h
  rw [← a.lower,pow_succ',← mul_assoc] at h
  exact (Nat.mul_le_mul_right _ (b.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).trans h

theorem width (T : ℕ) : fan T+1 ≤ 2^(17*T^5) := by
  have t : T ≤ T^5 := Nat.le_self_pow (by decide) _
  have f : T+1 ≤ 2^(T^5) := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) t)
  unfold fan GraphCover.capacity
  rw [show 17*T^5=T^5+16*T^5 by omega,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ f)
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _

theorem nodes (l : r ≤ T) : (fan T+1)^r ≤ 2^(17*T^6) := by
  rw [show 17*T^6 = 17*T^5*T by ring,pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < fan T+1) l).trans
    (Nat.pow_le_pow_left (width T) _)

theorem reserve {m : ℕ} (h : 1 ≤ T) (l : r ≤ T) (b : m ≤ 2^(prefixBits T/2)) :
    Safe T r m := by
  apply (Nat.mul_le_mul b (nodes l)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have u := Nat.pow_le_pow_right h (by decide : 6 ≤ 20)
  unfold prefixBits
  rw [mul_pow]
  omega

end QIso.Restriction

