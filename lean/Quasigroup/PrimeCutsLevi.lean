import Quasigroup.InnerLayerClassical
import Quasigroup.PrimeCutsSites

/-! Tests on every perfect central extension follow from lifting the special linear group alone. No multiplier estimate for a form group enters here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Separation.InnerLayer Trim Parabolic Hyperbolic Matrix
variable {K : Type u} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {X : Type u} [AddCommGroup X] [Module K X]

theorem all_tests (r : 43 ≤ l)
    (w : a^8 < 2^((l-14)/2)) (ratio : a*10 ≤ ((l-10)/8)^2*b)
    (S : Axes K X) (big : l ≤ Module.finrank K X) :
    Tests S.group p a b := by
  have many := S.deep (r.trans big)
  obtain ⟨u,_,_,_,v⟩ := S.sizes
  obtain ⟨m,d⟩ := u
  have test : a^8 < 2^(S.rank-2) := w.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have t : a*10 ≤ m^2*b := ratio.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  intro Y g fin f sur pf c
  cases S with
  | linear e => exact linear_tests (K := K) (p := p) d many test t f sur pf c
  | split O h C => exact form_tests (p := p) d many test t (sign h) f sur pf c

end QIso.PrimeCuts

