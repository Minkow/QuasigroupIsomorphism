import Quasigroup.JointFullTranslate
import Quasigroup.JointEquivariantProjection

/-! A small submodule stable under both actions would give a
proper ambient submodule of vectors with small full hulls. -/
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


local notation "Lin" => Module.End

theorem full_gap (h : NoSplit (⊤ : Subgroup Q.G)) (n : H.Normal) (x : Q.X) :
    4*dim (fullHull H x) < Q.a ∨ 3*Q.a < 4*dim (fullHull H x) := by
  have e : finrank (ZMod p) (Q.X ⧸ fullHull H x) + dim (fullHull H x) = Q.a :=
    (fullHull H x).finrank_quotient_add_finrank
  by_contra! d
  apply h
  refine ⟨x,fullHull H x,?_,d.2,?_⟩
  · intro a y m
    have t := full_acts n a.val (show y ∈ fullHull H x from m)
    rw [show a.val • x = x from a.property.2] at t
    exact t
  change 4 * finrank (ZMod p) (Q.X ⧸ fullHull H x) ≤ 3*Q.a
  omega

theorem full_scale (c : ZMod p) :
    dim (fullHull H (c • x)) ≤ dim (fullHull H x) :=
  Submodule.finrank_mono (full_le full_stable ((fullHull H x).smul_mem c self_full))

theorem full_short_sum (h : NoSplit (⊤ : Subgroup Q.G)) (n : H.Normal)
    (a : 4 * dim (fullHull H x) < Q.a) (b : 4 * dim (fullHull H y) < Q.a) :
    4 * dim (fullHull H (x+y)) < Q.a := by
  have t : dim (fullHull H (x+y)) ≤ dim (fullHull H x) + dim (fullHull H y) := by
    apply (Submodule.finrank_mono full_sum).trans
    exact (Nat.le_add_right _ _).trans ((fullHull H x).finrank_sup_add_finrank_inf_eq _).le
  exact (full_gap h n (x+y)).resolve_right (by omega)

theorem full_nonzero (h : NoSplit (⊤ : Subgroup Q.G)) (r : Q.Irreducible)
    (pos : 0 < Q.a) (n : H.Normal) (tiny : 4 * dim (fullHull H x) < Q.a) : x = 0 := by
  by_contra nz
  let W : Submodule (ZMod p) Q.X :=
    { carrier := {y | 4 * dim (fullHull H y) < Q.a}
      zero_mem' := by
        have t := (Nat.mul_le_mul_left 4 (full_scale (x := x) (H := H) 0)).trans_lt tiny
        rw [zero_smul] at t
        exact t
      add_mem' := fun a b => full_short_sum h n a b
      smul_mem' := fun c _ a => (Nat.mul_le_mul_left 4 (full_scale c)).trans_lt a }
  have eq := r.spans (U := W) nz (fun g => by
    change 4 * dim (fullHull H (g • x)) < Q.a
    rwa [full_rank n])
  obtain ⟨v,large⟩ := full_cyclic r n pos
  have vsmall : 4 * dim (fullHull H v) < Q.a := (show v ∈ W by rw [eq]; trivial)
  rw [large,dim,finrank_top] at vsmall
  unfold Problem.a at vsmall
  omega

end QIso.Tensor.Problem
