import Quasigroup.PrimeCutsLifts

/-! Choose one small central extension per retained factor and obtain the site coverage there. All numerical conditions use the original threshold and the total group size bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Trim Parabolic Hyperbolic Matrix
variable {Y : Type u} [Group Y] {K : Type u} [Field K] {s : Shape K}
  {p n m : ℕ}

variable [Finite K] [Fact p.Prime] [CharP K p] (law : Multipliers.{u})
  (r : 43 ≤ l) (w : a^8 < 2^((l-14)/2)) (ratio : a*10 ≤ ((l-10)/8)^2*b)
include law r w ratio

variable {X : Type u} [AddCommGroup X] [Module K X]

theorem lift (A : Axes K X) (big : l ≤ Module.finrank K X) :
    Nonempty (Lift A.group p a b) := by
  have many := A.deep (r.trans big)
  obtain ⟨u,_,_,_,v⟩ := A.sizes
  obtain ⟨m,d⟩ := u
  have test : a^8 < 2^(A.rank-2) := w.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have t : a*10 ≤ m^2*b := ratio.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  cases A with
  | linear e => exact linear_lift law d many test t
  | split O h C => exact form_lift law d many test t h

end QIso.PrimeCuts

