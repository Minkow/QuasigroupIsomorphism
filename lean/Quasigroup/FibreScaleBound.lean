import Quasigroup.FibreScaleChain

/-! Reserve one extra coordinate for a unary request and up to three for a row. Inclusions cost zero. The starting estimate is for the kernel on the current base only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable {X Y O : Type u} [Group X] [Group Y] [Group O] [Finite X] [Finite Y]
    {π : Y →* O} (f : X →* Y)

structure Bound (π : Y →* O) (n k a : ℕ) : Prop where
  size : bits π.ker ≤ k*(costLog n:ℝ)^2 + a*k*(costLog n:ℝ)
  mass : xi π.ker ≤ 2*((k:ℝ)*costLog n) + a*k*(costLog n:ℝ)

namespace Bound
variable {a : ℕ} (u : Bound π n k a)
include u

theorem add {b : ℕ} (big : 2 ≤ n) (s : Nat.card f.ker ≤ n^(k*b)) :
    Bound (π.comp f) n k (a+b) := by
  have h := log_kernel f big s
  constructor
  · refine (chain_size f).trans ((add_le_add h u.size).trans_eq ?_)
    rw [Nat.cast_add]
    ring
  refine (chain_mass f).trans ((add_le_add h u.mass).trans_eq ?_)
  rw [Nat.cast_add]
  ring

theorem mono (h : Function.Injective f) : Bound (π.comp f) n k a := by
  have p : bits f.ker = 0 := by
    rw [bits,(MonoidHom.ker_eq_bot_iff _).mpr h,Subgroup.card_bot,Nat.cast_one,
      Real.logb_one]
  exact ⟨(chain_size f).trans (by rw [p,zero_add]; exact u.size),
    (chain_mass f).trans (by rw [p,zero_add]; exact u.mass)⟩

theorem paid (h : a ≤ 4) : Paid π n k := by
  have p : (a:ℝ) ≤ 4 := by exact_mod_cast h
  have q : 1 ≤ (costLog n:ℝ) := by unfold costLog; push_cast; linarith
  constructor
  · refine u.size.trans ?_
    have r : (costLog n:ℝ) ≤ (costLog n:ℝ)^2 := by nlinarith
    have m := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (a:ℝ)*k)
    refine le_trans (add_le_add le_rfl m) ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (k:ℝ))]) (sq_nonneg _)
  refine u.mass.trans ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (k:ℝ))]) (by positivity)

end Bound

end QIso.FibreScale

