import Quasigroup.AxisOrbitIndex

/-! Multiply the index comparisons down the lower central series. The common exponent is kept until the last step, so there is no rounding cost per layer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

def keeps (H C L : Subgroup G) (r : ℕ) :=
  H.relIndex L ^ r ≤ H.relIndex (L ⊓ C) ^ r * H.relIndex L ^ 6

variable [Finite G] {C : Subgroup G}

theorem step [R.Normal] (low : R ≤ L) (a : keeps H C R r)
    (b : keeps (mid H L R) C L r) : keeps H C L r := by
  unfold keeps at *
  rw [←divide H low,mul_pow,mul_pow]
  refine (Nat.mul_le_mul a b).trans ?_
  have h := Nat.pow_le_pow_left (central H C low) r
  rw [mul_pow] at h
  exact le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _))
    (Nat.mul_le_mul_right _ h)

theorem chain [N.Normal] [Group.IsNilpotent N]
    (each : ∀ i, keeps (mid H (level N (i+1)) (level N (i+2))) C (level N (i+1)) r) :
    keeps H C N r := by
  have f : ∀ j i, level N (i+j+1) = ⊥ → keeps H C (level N (i+1)) r := by
    intro j
    induction j with
    | zero =>
      intro i e
      rw [Nat.add_zero] at e
      rw [e,keeps,bot_inf_eq,relIndex_bot_right,one_pow,one_pow,one_mul]
    | succ j ih =>
      intro i e
      refine step (decrease N (Nat.le_succ (i+1))) (ih (i+1) ?_) (each i)
      rwa [show i+1+j+1 = i+(j+1)+1 by omega]
  exact f (Group.nilpotencyClass N) 0 (by
    rw [Nat.zero_add]; exact Weighted.class_iff.mpr le_rfl)

omit [Finite G] in
theorem price (h : keeps H C N r) {b d : ℕ} (width : H.relIndex N ≤ 2^d)
    (many : 0 < r) (fit : 6*d ≤ b*r) :
    H.relIndex N ≤ 2^b * H.relIndex (N ⊓ C) := by
  apply (Nat.pow_le_pow_iff_left many.ne').mp
  rw [mul_pow,←pow_mul,mul_comm]
  refine h.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left width _).trans ?_))
  rw [←pow_mul,Nat.mul_comm d 6]
  exact Nat.pow_le_pow_right (by decide) fit

end QIso.AxisOrbit

