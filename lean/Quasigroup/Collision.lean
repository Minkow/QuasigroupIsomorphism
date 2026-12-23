import Quasigroup.LeaveOut
import Quasigroup.CosetLaw
import Quasigroup.OffCentre

/-! Convert a rare fresh escape into a large atom and hence into an
order bound for the sample-generated subgroup. No uniformity of the
input distribution is assumed. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]
namespace Law
variable (μ : Law Ω)

theorem escape_collision (X : Ω → G) (J : AddSubgroup G) :
    (μ.prod μ).outside (minus X X) J =
    μ.avg (fun w => 1 - μ.dist (quotient J X) (quotient J X w)) := by
  rw [outside,avg_prod]
  refine μ.avg_congr fun a => ?_
  rw [dist,← μ.avg_const 1,← avg_sub]
  apply μ.avg_congr
  intro b
  simp only [minus, quotient_eq]
  split <;> norm_num

theorem large_atom (X : Ω → G) (J : AddSubgroup G)
    (h : (μ.prod μ).outside (minus X X) J ≤ 1/64) :
    ∃ a, 1 - μ.dist (quotient J X) a ≤ 1/64 := by
  rw [escape_collision] at h
  obtain ⟨w,hw⟩ := μ.avg_witness fun w => 1 - μ.dist (quotient J X) (quotient J X w)
  exact ⟨_,hw.trans h⟩

theorem small_quotient (X : Ω → G) (J : AddSubgroup G)
    (h : (μ.prod μ).outside (minus X X) J ≤ 1/64) :
    μ.ent (quotient J X) ≤ 4*μ.dR μ X X := by
  obtain ⟨a,ha⟩ := μ.large_atom X J h
  have h₁ := μ.concentrated (quotient J X) a ha
  have h₂ : μ.dR μ (quotient J X) (quotient J X) ≤ μ.dR μ X X :=
    μ.projected_distance _ X
  unfold dR at h₂ ⊢
  linarith

end Law

namespace Prob
variable [Fintype G]

theorem sample_distance (Y : Prob G) (J : AddSubgroup G) {k : ℝ}
    (miss : (Y.draw.prod Y.draw).outside (minus Y.val Y.val) J ≤ 1/64)
    (hd : Y.distance Y ≤ 2*k) :
    Y.distance (flat J) ≤ Y.cost J + 4*k := by
  have h := Y.draw.small_quotient Y.val J miss
  rw [← distance_of,realize_of] at h
  rw [distance_cost]
  linarith [Y.bits_gap J]

theorem dist_nonneg (R S : Prob G) : 0 ≤ R.distance S := by
  rw [← realize_of R,← realize_of S,distance_of]
  exact dR_nonneg _ _ _ _

theorem symmetric (R S : Prob G) : R.distance S = S.distance R := by
  rw [← realize_of R,← realize_of S,distance_of,distance_of,dR_comm]

end Prob
end QIso.Entropy
