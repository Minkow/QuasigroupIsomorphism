import Quasigroup.InterpolateFast

/-! Integer parameters for the running-time analysis. In the application L can grow with the input. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t

structure Size (m n b w D L : ℕ) : Prop where
  dim : 1 ≤ D
  positive : 1 ≤ L
  points : bits m ≤ D
  values : n ≤ 2^D
  scale : D ≤ 2^L
  density : b ≤ 2^L
  fibers : w ≤ 2^L

namespace Size
variable {m n b w D L : ℕ} (s : Size m n b w D L)
include s

theorem source_bound : m ≤ 2^D :=
  (ceiling m).le.trans (Nat.pow_le_pow_right (by decide) s.points)

theorem depth : bits (4*b) ≤ 4*L := by
  have u : 4*b ≤ 2^(L+2) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul_left _ s.density
  have a := s.positive
  exact (bit_bound u).trans (by omega)

theorem probe_cap : lengthCap m b ≤ 2^(8*L) := by
  have a := s.positive
  have j : bits m ≤ 2^L := s.points.trans s.scale
  have k : bits (4*b) ≤ 4*2^L :=
    s.depth.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := L)).le)
  have u : 1 ≤ (2:ℕ)^L * 2^L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    _ ≤ 2*2^L*(2*2^L*(4*2^L)+2^L*2^L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ s.density)
        (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ j) k) u)
    _ = 18*(2^L*2^L*2^L) := by ring
    _ ≤ 2^5*(2^L*2^L*2^L) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(5+(L+L+L)) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem labels_cap : lengthCap m b*w+1 ≤ 2^(10*L) := by
  have a := s.positive
  have e : lengthCap m b*w ≤ 2^(9*L) := calc
    _ ≤ 2^(8*L) * 2^L := Nat.mul_le_mul s.probe_cap s.fibers
    _ = _ := by rw [← pow_add,show 8*L+L=9*L by omega]
  calc
    _ ≤ 2^(9*L) + 2^(9*L) := Nat.add_le_add e (Nat.pow_pos (by decide))
    _ = 2^(9*L+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem family_cap :
    (m^2+1)^bits (4*b) ≤ 2^(8*D*L) := by
  apply (square_cover _ _).trans
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.points) s.depth).trans_eq ?_
  ring

end Size

end QIso.Interpolate

