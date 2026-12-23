import Quasigroup.JointOrbitHull

/-! If all vector tests fail, vectors with small cyclic subspaces
form a submodule invariant under the whole ambient group. -/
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


theorem hull_gap (h : NoSplit (⊤ : Subgroup Q.G)) (n : H.Normal) (x : Q.X) :
    4*dim (hull H x) < Q.a ∨ 3*Q.a < 4*dim (hull H x) := by
  have e : finrank (ZMod p) (Q.X ⧸ hull H x) + dim (hull H x) = Q.a :=
    (hull H x).finrank_quotient_add_finrank
  by_contra! d
  apply h
  refine ⟨x,hull H x,?_,d.2,?_⟩
  · intro a y m
    have t := hull_acts n a.val (show y ∈ hull H x from m)
    rw [show a.val • x = x from a.property.2] at t
    exact t
  change 4 * finrank (ZMod p) (Q.X ⧸ hull H x) ≤ 3*Q.a
  omega

theorem hull_scale (c : ZMod p) : hull H (c • x) ≤ hull H x :=
  hull_le hull_stable ((hull H x).smul_mem _ self_hull)

theorem hull_sum_bound (H : Subgroup Q.G) (x y : Q.X) :
    dim (hull H (x+y)) ≤ dim (hull H x) + dim (hull H y) := by
  apply (Submodule.finrank_mono hull_sum).trans
  exact (Nat.le_add_right _ _).trans ((hull H x).finrank_sup_add_finrank_inf_eq _).le

def shortSpace (h : NoSplit (⊤ : Subgroup Q.G)) (n : H.Normal)
    (pos : 0 < Q.a) : Submodule (ZMod p) Q.X where
  carrier := {x | 4*dim (hull H x) < Q.a}
  zero_mem' := by
    have s : Stable H (⊥ : Submodule (ZMod p) Q.X) := by
      intro g z hz
      rw [show z = 0 from hz,smul_zero]
      exact (⊥ : Submodule (ZMod p) Q.X).zero_mem
    have t : hull H (0:Q.X) = ⊥ := bot_unique (hull_le s (Submodule.zero_mem _))
    change 4*dim (hull H 0) < Q.a
    rw [dim,Submodule.finrank_eq_zero.mpr t,mul_zero]
    exact pos
  add_mem' := by
    intro x y a b
    change 4 * dim (hull H x) < Q.a at a
    change 4 * dim (hull H y) < Q.a at b
    exact (hull_gap h n (x+y)).resolve_right (by have := hull_sum_bound H x y; omega)
  smul_mem' c _ u := (Nat.mul_le_mul_left _ (Submodule.finrank_mono (hull_scale c))).trans_lt u

end QIso.Tensor.Problem
