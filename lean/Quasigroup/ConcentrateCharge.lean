import Quasigroup.ConcentrateTotal
import Quasigroup.ConcentrateRank

/-! Sum the actual number of groups in the adaptive trial lists over all tested points. A rejected point contributes no entropy search. -/
noncomputable section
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
variable {x : X}
open Middle
variable (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)
variable {l m : ℕ} (cond : Conditions W g d η)
  (r : Reserve W g l m) (b : Large A W g k d η)

def charge (W d k : ℕ) (x : X) :=
  if v : accept A k x = true then
    letI := nonempty_coe_sort.mpr (positive A v)
    ∑ i ∈ range (5*d+1), probes (slice A k x) W i
  else 0

include h in
theorem probes_per (v : 1 ≤ k) :
    charge A W d k x ≤ (5*d+1)*2^(d*probeCap W k) := by
  unfold charge
  split
  · rename_i y
    letI := nonempty_coe_sort.mpr (positive A y)
    have t := (fixed A y h v).2
    simpa using sum_le_card_nsmul _ _ _ (fun i _ => t i :
      ∀ i ∈ range (5*d+1), probes (slice A k x) W i ≤ 2^(d*probeCap W k))
  exact Nat.zero_le _

variable {J : Type w} (L : Finset J) (f : J → Finset X) (y : J → X)
include cond h in
theorem combined (room : l ≤ g) (cap : L.card ≤ 2^(d*(l+1)))
    (m₀ : 1 ≤ k) (small : k ≤ level W g 11) (z : 1 ≤ ζ*W) :
    (↑(∑ j ∈ L, charge (f j) W d k (y j)):ℝ) ≤ 2^(ζ*d^2/16) := by
  apply le_trans _ (all_trials cond small room z cap).2
  apply Nat.cast_le.mpr
  rw [searchCap,mul_assoc]
  simpa only [smul_eq_mul] using sum_le_card_nsmul L _ _ (fun j _ =>
    probes_per (f j) (x := y j) h m₀)

end QIso.Concentration

