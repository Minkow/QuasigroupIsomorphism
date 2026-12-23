import Quasigroup.JointMaxCore
import Quasigroup.JointCenter

/-! A proper maximum cyclic span forces a regular orbit for a
normal quasisimple marginal. The proof uses the original action and does
not identify an endomorphism field. -/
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

open Subgroup Moving
variable {R : Subgroup Q.Marginal}

abbrev onMarginal (R : Subgroup Q.Marginal) : Q.preimage R →* R :=
  Q.singleMap.subgroupComap R

theorem marginal_onto (R : Subgroup Q.Marginal) : Function.Surjective (onMarginal R) :=
  Q.singleMap.subgroupComap_surjective_of_surjective R
    (SmallSlot.action Q.G Q.X).rangeRestrict_surjective

theorem marginal_identity (g : Q.preimage R) (h : ∀ z : Q.X, g • z = z) :
    onMarginal R g = 1 :=
  Subtype.ext (Subtype.ext (AddEquiv.ext h))

theorem MaxHull.regular (d : MaxHull (Q.preimage R) x) (r : Q.Irreducible)
    (n : R.Normal) (q : Quasi R) (e : MinHull (Q.preimage R) y)
    (miss : y ∉ hull (Q.preimage R) x) (g : Q.preimage R) (h : g • x = x) :
    onMarginal R g = 1 := by
  have normal := n.comap Q.singleMap
  apply marginal_identity
  by_cases c : onMarginal R g ∈ center R
  · apply d.fixed_all r normal e h
    intro a z
    exact center_commutes (R := R) ⟨_,c⟩ a z
  let K : Subgroup (Q.preimage R) := (stabilizes y).normalCore
  have m : g ∈ K := d.core normal e miss h
  have full : K.map (onMarginal R) = ⊤ := q.generate
    ((inferInstance : K.Normal).map _ (marginal_onto R)) (mem_map_of_mem _ m) c
  apply r.normal_fixed normal e.1 _ g
  intro a
  have u : onMarginal R a ∈ K.map (onMarginal R) := by rw [full]; trivial
  obtain ⟨b,v,t⟩ := mem_map.mp u
  have eq : b • y = a • y :=
    congrArg (fun z : R => z.val.val y) t
  exact eq.symm.trans ((stabilizes y : Subgroup (Q.preimage R)).normalCore_le v)

end QIso.Tensor.Problem
