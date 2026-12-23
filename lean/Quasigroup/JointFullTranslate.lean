import Quasigroup.JointFullHull

/-! The commuting algebra is normalized along with the subgroup.
In particular the full hull is fixed by its generator's stabilizer. -/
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

theorem BothStable.tr (s : BothStable H U) (n : H.Normal) (g : Q.G) :
    BothStable H (Problem.tr g U) := by
  refine ⟨s.action.tr n g,?_⟩
  rintro f h _ ⟨a,m,rfl⟩
  let v := (operator p Q.X g⁻¹).comp (f.comp (operator p Q.X g))
  have z : Intertwines H v := by
    intro y w
    change g⁻¹ • f (g • (y.val • w)) = y.val • (g⁻¹ • f (g • w))
    have e := h ⟨g*y.val*g⁻¹,n.conj_mem _ y.property g⟩ (g • w)
    change f ((g*y.val*g⁻¹) • (g • w)) = (g*y.val*g⁻¹) • f (g • w) at e
    rw [mul_smul,inv_smul_smul,mul_smul,mul_smul,mul_smul] at e
    rw [e,inv_smul_smul]
  exact ⟨v a,s.algebra v z a m,smul_inv_smul g (f (g • a))⟩

theorem full_rank (n : H.Normal) (g : Q.G) (x : Q.X) :
    dim (fullHull H (g • x)) = dim (fullHull H x) := by
  have a (g : Q.G) (x : Q.X) : dim (fullHull H (g • x)) ≤ dim (fullHull H x) :=
    (Submodule.finrank_mono (full_le (full_stable.tr n g) (tr_mem g self_full))).trans
      (tr_eq g (fullHull H x)).le
  exact le_antisymm (a g x) (by simpa only [inv_smul_smul] using a g⁻¹ (g • x))

theorem full_acts (n : H.Normal) (g : Q.G) (h : y ∈ fullHull H x) :
    g • y ∈ fullHull H (g • x) := by
  have le : fullHull H x ≤ tr g⁻¹ (fullHull H (g • x)) := by
    apply full_le (full_stable.tr n g⁻¹)
    simpa only [inv_smul_smul] using
      tr_mem g⁻¹ (self_full (x := g • x) (H := H))
  obtain ⟨a,b,e⟩ := le h
  have t : g⁻¹ • a = y := e
  rw [←t,smul_inv_smul]
  exact b

end QIso.Tensor.Problem
