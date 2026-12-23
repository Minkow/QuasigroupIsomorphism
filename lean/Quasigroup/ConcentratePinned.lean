import Quasigroup.ConcentrateOutput
import Quasigroup.ConcentrateRank
import Quasigroup.ConcentrateTotal

/-! A short annihilator supplies independent dual vectors. Otherwise retain the subgroup itself with the transported list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast Shifts
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
open Middle
variable {l m : ℕ} (cond : Conditions W g d η)
  (r : Reserve W g l m) (z : 1 ≤ ζ*W)
  {J : Type w} (H : Finset J) (A : AddSubgroup X) (B : J → AddSubgroup Y)

theorem dual_names (f : (X →+ ZMod p) ≃+ (Y →+ ZMod p))
    (v : Thinning.dualRelated p (pinned H A B) f) :
    Thinning.Related H (ann p A) (fun j => ann p (B j)) f := by
  obtain ⟨e,⟨j,t,x⟩,rfl⟩ := v
  refine ⟨j,t,?_⟩
  dsimp only
  rw [← x]
  exact ann_move _ _

include cond r z in
theorem pinned_exit (prime : p ≤ 2^W)
    (b : k ≤ level W g 11)
    (names : H.card ≤ 2^(d*(l+1)))
    (s : (2:ℝ)^(η*d/2) ≤ Nat.card A) (t : 2^g ≤ A.index) :
    Exit p d η ζ (pinned H A B) := by
  rcases le_total ((2:ℝ)^(η*d)) (A.index:ℝ) with v|v
  · obtain ⟨a,y⟩ := all_trials cond b (by have := (price cond r).1; omega) z names
    exact Or.inr (space H A B s v ((Nat.cast_le.mpr a).trans y))
  obtain ⟨e,c⟩ := room_after cond r prime
  refine Or.inl (Or.inr (Thinning.restrict
    (Thinning.short H (fun j => ann p (B j)) cond.inverse cond.one (Nat.succ_pos _)
      e names (S := ann p A) ?_ ?_) (dual_names H A B)))
  · rwa [Energy.num,ann_size]
  rw [ann_size]
  exact c.trans t

end QIso.Concentration

