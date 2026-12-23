import Quasigroup.InterpolateSize

/-! A single bound covers the full sample family, every completed candidate, and the direct branch. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
namespace Size
variable {m n b w D L : ℕ} (s : Size m n b w D L)
include s

theorem images : n^bits (4*b) ≤ 2^(4*D*L) := by
  calc
    _ ≤ (2^D)^bits (4*b) := Nat.pow_le_pow_left s.values _
    _ = 2^(D*bits (4*b)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left D s.depth).trans_eq (by ring))

theorem extras : n^(4*b).log2+1 ≤ 2^(4*D*L+1) := by
  have e : (4*b).log2 ≤ 4*L := (Nat.le_succ _).trans s.depth
  have a : n^(4*b).log2 ≤ 2^(4*D*L) := by
    apply (Nat.pow_le_pow_left s.values _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left D e).trans_eq (by ring))
  rw [pow_succ,mul_two]
  exact Nat.add_le_add a (Nat.pow_pos (by decide))

theorem seed_factor : (lengthCap m b*w+1)^m.log2 ≤ 2^(10*D*L) := by
  apply (Nat.pow_le_pow_left s.labels_cap _).trans
  rw [← pow_mul]
  have a : m.log2 ≤ D := (Nat.le_succ _).trans s.points
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left (10*L) a).trans_eq (by ring))

theorem aggregate : budget m n b w ≤ 2^(26*D*L) := by
  have u := Nat.le_mul_of_pos_right D s.positive
  have v := Nat.le_mul_of_pos_left L s.dim
  have p : 1 ≤ D*L := Nat.mul_pos s.dim s.positive
  calc
    _ ≤ 2^D * (2^(10*L) * (2^(10*D*L)*2^(4*D*L+1))) :=
      Nat.mul_le_mul s.source_bound (Nat.mul_le_mul ((Nat.le_succ _).trans s.labels_cap)
        (Nat.mul_le_mul s.seed_factor s.extras))
    _ = 2^(D+(10*L+(10*D*L+(4*D*L+1)))) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (by simp only [mul_assoc]; omega)

theorem envelope : (m^2+1)^bits (4*b) + n^bits (4*b) + budget m n b w + 1 ≤ 2^(28*D*L) := by
  have p : 1 ≤ D*L := Nat.mul_pos s.dim s.positive
  have r := s.family_cap.trans (Nat.pow_le_pow_right (by decide) (show 8*D*L ≤ 26*D*L by
    simp only [mul_assoc]; omega))
  have t := s.images.trans (Nat.pow_le_pow_right (by decide) (show 4*D*L ≤ 26*D*L by
    simp only [mul_assoc]; omega))
  calc
    _ ≤ 4*2^(26*D*L) := by have h := s.aggregate; have v : 0 < 2^(26*D*L) := Nat.pow_pos (by decide); omega
    _ = 2^(2+26*D*L) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simp only [mul_assoc]; omega)

end Size

end QIso.Interpolate

