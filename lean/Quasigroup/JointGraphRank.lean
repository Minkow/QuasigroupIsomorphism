import Quasigroup.JointMinimalOrbit

/-! A largest cyclic span cannot gain a kernel when a vector
from a disjoint invariant subspace is added. This is a rank identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}


theorem hull_exchange :
    hull H (x+y) ⊔ hull H y = hull H x ⊔ hull H y := by
  apply le_antisymm (sup_le hull_sum le_sup_right)
  refine sup_le (hull_le (hull_stable.sum hull_stable) ?_) le_sup_right
  exact Submodule.mem_sup.mpr ⟨x+y,self_hull,-y,(hull H y).neg_mem self_hull,add_neg_cancel_right x y⟩

theorem MaxHull.graph (d : MaxHull H x) (apart : hull H x ⊓ hull H y = ⊥) :
    hull H (x+y) ⊓ hull H y = ⊥ := by
  have a := (hull H (x+y)).finrank_sup_add_finrank_inf_eq (hull H y)
  have b := (hull H x).finrank_sup_add_finrank_inf_eq (hull H y)
  rw [apart,Submodule.finrank_eq_zero.mpr rfl,add_zero] at b
  rw [hull_exchange,b] at a
  apply Submodule.finrank_eq_zero.mp
  have k := d (x+y)
  unfold dim at k
  omega

theorem MaxHull.fixes (d : MaxHull H x) (apart : hull H x ⊓ hull H y = ⊥)
    {g : H} (fix : g • x = x) : g • y = y := by
  apply sub_eq_zero.mp
  have a : g • (x+y)-(x+y) ∈ hull H (x+y) := (hull H (x+y)).sub_mem
    (hull_stable g (x+y) self_hull) self_hull
  rw [smul_add,fix,add_sub_add_left_eq_sub] at a
  have m : g • y-y ∈ hull H (x+y) ⊓ hull H y :=
    ⟨a,(hull H y).sub_mem (hull_stable g y self_hull) self_hull⟩
  rw [d.graph apart] at m
  exact m

end QIso.Tensor.Problem
