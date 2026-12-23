import Quasigroup.JointIrreducible

/-! The minimum invariant subspace containing one vector is carried
to the corresponding space at the translated vector by any normalizer. -/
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


def hull (H : Subgroup Q.G) (x : Q.X) : Submodule (ZMod p) Q.X where
  carrier := {y | ∀ U : Submodule (ZMod p) Q.X, Stable H U → x ∈ U → y ∈ U}
  zero_mem' U _ _ := U.zero_mem
  add_mem' a b U s m := U.add_mem (a U s m) (b U s m)
  smul_mem' c _ a U s m := U.smul_mem c (a U s m)

theorem self_hull : x ∈ hull H x := fun _ _ h => h

theorem hull_le (s : Stable H U) (m : x ∈ U) : hull H x ≤ U := fun _ h => h U s m

theorem hull_stable : Stable H (hull H x) :=
  fun g y h U s m => s g y (h U s m)

theorem hull_rank (n : H.Normal) (g : Q.G) (x : Q.X) :
    dim (hull H (g • x)) = dim (hull H x) := by
  have a (g : Q.G) (x : Q.X) : dim (hull H (g • x)) ≤ dim (hull H x) :=
    (Submodule.finrank_mono (hull_le (hull_stable.tr n g) (tr_mem g self_hull))).trans
      (tr_eq g (hull H x)).le
  exact le_antisymm (a g x) (by simpa only [inv_smul_smul] using a g⁻¹ (g • x))

theorem hull_acts (n : H.Normal) (g : Q.G) (h : y ∈ hull H x) :
    g • y ∈ hull H (g • x) := by
  have le : hull H x ≤ tr g⁻¹ (hull H (g • x)) := by
    apply hull_le (hull_stable.tr n g⁻¹)
    simpa only [inv_smul_smul] using
      tr_mem g⁻¹ (self_hull (x := g • x) (H := H))
  obtain ⟨a,b,e⟩ := le h
  have t : g⁻¹ • a = y := e
  rw [←t,smul_inv_smul]
  exact b

theorem hull_sum : hull H (x+y) ≤ hull H x ⊔ hull H y :=
  hull_le (hull_stable.sum hull_stable) (Submodule.mem_sup.mpr ⟨x,self_hull,y,self_hull,rfl⟩)

end QIso.Tensor.Problem
