import Quasigroup.JointConjugates

/-! Build a balanced invariant space for the ambient point
stabilizer from a common envelope for the small submodules of its normal
subgroup. No action on the underlying letters is needed for the overgroup. -/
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


def insideAll (H : Subgroup Q.G) (U : Submodule (ZMod p) Q.X) :
    Submodule (ZMod p) Q.X where
  carrier := {x | ∀ g : H, g • x ∈ U}
  zero_mem' g := by rw [smul_zero]; exact U.zero_mem
  add_mem' a b g := by rw [smul_add]; exact U.add_mem (a g) (b g)
  smul_mem' c x a g := by
    change operator p Q.X g (c • x) ∈ U
    rw [map_smul]
    exact U.smul_mem c (a g)

theorem inside_le : insideAll H U ≤ U := by
  intro z hz
  simpa only [one_smul] using hz 1

theorem inside_stable : Stable H (insideAll H U) := by
  intro g z hz h
  rw [← mul_smul]
  exact hz _

theorem Stable.fix_tr (s : Stable (H ⊓ stabilizes x) U) (n : H.Normal)
    (g : Q.G) (e : g • x = x) : Stable (H ⊓ stabilizes x) (Problem.tr g U) := by
  rintro a _ ⟨y,hy,rfl⟩
  have b : g⁻¹*a.val*g ∈ H ⊓ stabilizes x := by
    refine ⟨n.conj_mem' _ a.property.1 _,?_⟩
    change (g⁻¹*a.val*g) • x = x
    rw [mul_smul,mul_smul,e,show a.val • x = x from a.property.2,inv_smul_eq_iff,e]
  refine ⟨_,s ⟨_,b⟩ _ hy,?_⟩
  change g • ((g⁻¹*a.val*g) • y) = a.val • (g • y)
  rw [mul_smul,mul_smul,smul_inv_smul]

theorem inside_lower (s : Stable (H ⊓ stabilizes x) U) (n : H.Normal)
    (envelope : ∀ W, Stable (H ⊓ stabilizes x) W → dim W = dim U → W ≤ V) :
    U ≤ insideAll (⊤ ⊓ stabilizes x) V := by
  intro z hz g
  exact envelope _ (s.fix_tr n g.val g.property.2) (tr_eq _ _) (tr_mem g.val hz)

end QIso.Tensor.Problem
