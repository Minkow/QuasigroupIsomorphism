import Quasigroup.ClusterResidual
import Quasigroup.ClusterSlack

/-! Both strict frequency margins hold for the prescribed floors and for arbitrarily varying fields and cardinality scales. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}
open Energy
variable {G : Type u} [AddCommGroup G] [Fintype G] {Y : Type v} [AddCommGroup Y] [Fintype Y] {S : Scale (G × Y)}

variable {η : ℝ}

theorem factor_lt (m : p ≤ 2^T) (pos : 0 < p)
    (budget : (listCost T d : ℝ) + densityBits d < η*d/2) :
    (((centerBound p T d)^2:ℕ) : ℝ)*tau d η < ((2^densityBits d : ℕ) : ℝ)⁻¹ := by
  have v : 0 < centerBound p T d := by unfold centerBound; positivity
  have a := (Nat.pow_le_pow_right v (by decide : 2 ≤ 4)).trans_lt (graph_power m)
  have r : (centerBound p T d)^2 ≤ 2^listCost T d :=
    a.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have c := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) budget
  rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast] at c
  rw [tau,← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  apply lt_of_le_of_lt _ c
  exact mul_le_mul (by exact_mod_cast r) (by push_cast; rfl) (by positivity) (by positivity)

theorem margins [Fact (Nat.Prime p)] (sq : Squarefree S.m) (m : p ≤ 2^T)
    (limit : S.factor ≤ 2048*T) (budget : (listCost T d : ℝ) + densityBits d < η*d/2)
    (s : needed d T ≤ densityBits d) :
    Margins S p (Fin (side d)) (2^densityBits d) (p^radius d) (width T) (tau d η) (rho d) := by
  refine ⟨sq,by positivity,by unfold rho; positivity,by unfold tau; positivity,
    factor_lt m (Fact.out : p.Prime).pos budget,?_⟩
  push_cast
  exact enough m limit s

end Paper
end QIso.Cluster

