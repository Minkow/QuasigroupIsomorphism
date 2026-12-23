import Quasigroup.NumberRange

/-! The upper bound for every short tuple plus its small image is absorbed by one point, including all persistent prefixes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
open Filter
variable {T d p r b : ℕ} {η : ℝ}

def extra (T d : ℕ) := 2*prefixBits T+T*rankCut d

theorem extra_le (hd : 1 ≤ (d:ℝ)) (t : 2 ≤ T)
    (w : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ))
    (z : (prefixBits T:ℝ) ≤ (d:ℝ)^(0.00004:ℝ)) :
    (extra T d : ℝ)*T ≤ 4*(d:ℝ)^(0.520002:ℝ) := by
  have f := z.trans (Real.rpow_le_rpow_of_exponent_le hd
    (by norm_num : (0.00004:ℝ) ≤ 0.52))
  have h : 1 ≤ (T:ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ T)
  have a := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (prefixBits T)) h
  have b := (scale hd z).2
  unfold extra
  push_cast
  calc
    _ ≤ 4*(d:ℝ)^(0.52:ℝ)*(T:ℝ)^2 := by
      apply le_trans (mul_le_mul_of_nonneg_right (show
        2*(prefixBits T:ℝ)+T*(rankCut d:ℝ) ≤ 4*(d:ℝ)^(0.52:ℝ)*T from by
          nlinarith [mul_le_mul_of_nonneg_right f (Nat.cast_nonneg T),
            mul_le_mul_of_nonneg_left b (Nat.cast_nonneg T)]) (Nat.cast_nonneg T))
      exact le_of_eq (by ring)
    _ ≤ 4*(d:ℝ)^(0.52:ℝ)*((d:ℝ)^(0.000001:ℝ))^2 := by gcongr
    _ = _ := by
      rw [mul_assoc,← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
      norm_num

structure Fits (T d r : ℕ) (η : ℝ) : Prop where
  types : 2 ≤ T
  positive : 0 < r
  few : r ≤ 2*T
  many : 2 ≤ η*r
  rank : r ≤ rankCut d
  room : (extra T d:ℝ) < η*d

theorem fits :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      ∀ η : ℝ, 1 ≤ η*T → Fits T d (lengthCap η) η := by
  filter_upwards [eventually_ge_atTop 1,prefix_limit,Cluster.Paper.limit
    (by norm_num : (0.520002:ℝ) < 1) 4] with d hd u y
  intro T t w η a
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨_,pos,num,many⟩ := parameter t a
  refine ⟨t,pos,num,many,num.trans (scale h (u _ w)).1,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg T)
  refine (extra_le h t w (u _ w)).trans_lt (y.trans_le ?_)
  rw [Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg d)]

end Paper
end QIso.Numbering

