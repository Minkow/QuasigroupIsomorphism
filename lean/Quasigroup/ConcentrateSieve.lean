import Quasigroup.ConcentrateSlice

/-! Exact comparisons for the sparse common-neighbor filter. The resulting set commutes with any additive relabeling of the input. -/
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)

theorem rejected_eq (x u : X) :
    rejected A k x u = Energy.partners A (Energy.popularSums A (radius k))
      (radius k^2*Energy.num A/32) x u := by
  ext v
  simp only [rejected,near_eq,common_eq,Energy.partners,Energy.bad,mem_filter]
  apply and_congr_right
  intro _
  rw [lt_div_iff₀ (by norm_num),show radius k^2 = (((2:ℝ)^(k+1))^2)⁻¹ by
    rw [radius_eq,inv_pow],inv_mul_eq_div,lt_div_iff₀ (by positivity),mul_assoc]
  unfold Energy.num
  norm_cast

theorem slice_eq (x : X) : slice A k x = Energy.piece A (radius k) x := by
  ext u
  simp only [slice,near_eq,rejected_eq,Energy.piece,Energy.kept,mem_filter]
  apply and_congr_right
  intro _
  rw [le_div_iff₀ (by norm_num),show radius k * Energy.num A =
    Energy.num A/2^(k+1) by rw [radius_eq,inv_mul_eq_div],
    le_div_iff₀ (by positivity),mul_assoc]
  unfold Energy.num
  norm_cast

include c in
theorem slice_move (x : X) : Energy.carries e.toEquiv (slice S k x) (slice T k (e x)) := by
  rw [slice_eq,slice_eq]
  exact Energy.equivariant c _ _

end QIso.Concentration

