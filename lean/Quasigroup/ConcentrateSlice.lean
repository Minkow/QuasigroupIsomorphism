import Quasigroup.ConcentrateExtent
import Quasigroup.EnergyChange

/-! Exact popular pairs, common neighbors, and discarded partners. Both strict and weak comparisons are on natural numbers. -/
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

def popular (k : ℕ) :=
  univ.filter fun z : X =>
    A.card ≤ 2^(k+1) * ((A ×ˢ A).filter fun b => b.1 + b.2 = z).card
def near (k : ℕ) (x : X) := A.filter fun y => x+y ∈ popular A k
def common (k : ℕ) (u v : X) :=
  A.filter fun y => y+u ∈ popular A k ∧ y+v ∈ popular A k
def rejected (k : ℕ) (x u : X) :=
  (near A k x).filter fun v => (common A k u v).card * (32 * (2^(k+1))^2) < A.card
def slice (k : ℕ) (x : X) :=
  (near A k x).filter fun u => (rejected A k x u).card * (8 * 2^(k+1)) ≤ A.card

noncomputable def radius (k : ℕ) := dyadic k / 2

theorem radius_eq : radius k = ((2:ℝ)^(k+1))⁻¹ := by
  rw [radius,dyadic,pow_succ,mul_inv,div_eq_mul_inv]

theorem rpos (k : ℕ) : 0 < radius k := half_pos (dyadic_pos k)

theorem popular_eq : popular A k = Energy.popularSums A (radius k) := by
  ext z
  simp only [popular,mem_filter,mem_univ,true_and,Energy.popularSums,Energy.is_common,
    Energy.num,radius_eq]
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^(k+1))]
  unfold Energy.freq Energy.num Energy.sums
  norm_cast
  have v : ((A ×ˢ A).filter fun b => b.1+b.2=z) =
      @Finset.filter _ (fun a : X × X => a.1+a.2=z)
        (fun _ => Classical.propDecidable _) (A ×ˢ A) := by
    ext b
    simp only [mem_filter]
  rw [v]

theorem near_eq (x : X) :
    near A k x = Energy.nextTo A (Energy.popularSums A (radius k)) x := by
  ext y
  simp only [near,popular_eq,Energy.nextTo,mem_filter]

theorem common_eq (u v : X) :
    common A k u v = Energy.bridge A (Energy.popularSums A (radius k)) u v := by
  ext y
  simp only [common,popular_eq,Energy.bridge,Energy.linked,mem_filter]

end QIso.Concentration

