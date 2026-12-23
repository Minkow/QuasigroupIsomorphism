import Quasigroup.TensorFrontier

/-! Move a submodule by ambient elements. Normality preserves the
invariance condition and invertibility preserves the rank. -/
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

abbrev dim (U : Submodule (ZMod p) Q.X) := finrank (ZMod p) U
abbrev tr (g : Q.G) (U : Submodule (ZMod p) Q.X) := U.map (operator p Q.X g)
abbrev Stable (H : Subgroup Q.G) (U : Submodule (ZMod p) Q.X) :=
  InvariantUnder H U.toAddSubgroup

theorem tr_mem (g : Q.G) {x : Q.X} (h : x ∈ U) : g • x ∈ tr g U := ⟨x,h,rfl⟩

theorem tr_eq (g : Q.G) (U : Submodule (ZMod p) Q.X) : dim (tr g U) = dim U := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  apply le_trans _ (Submodule.finrank_map_le (operator p Q.X g⁻¹) (tr g U))
  apply Submodule.finrank_mono
  intro x hx
  exact ⟨g • x,tr_mem g hx,inv_smul_smul g x⟩

theorem Stable.tr (h : Stable H U) (n : H.Normal) (g : Q.G) :
    Stable H (Problem.tr g U) := by
  rintro a _ ⟨x,hx,rfl⟩
  let b : H := ⟨g⁻¹*a.val*g,n.conj_mem' _ a.property g⟩
  refine ⟨b • x,h b _ hx,?_⟩
  change g • ((g⁻¹*a.val*g) • x) = a.val • (g • x)
  rw [mul_smul,mul_smul,smul_inv_smul]

theorem Stable.sum (h : Stable H U) (k : Stable H V) : Stable H (U ⊔ V) := by
  intro g x hx
  obtain ⟨u,m,v,n,rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ V from hx)
  exact Submodule.mem_sup.mpr ⟨_,h g u m,_,k g v n,(smul_add g u v).symm⟩

theorem Stable.meet (h : Stable H U) (k : Stable H V) : Stable H (U ⊓ V) :=
  fun g _ hx => ⟨h g _ hx.1,k g _ hx.2⟩

theorem escapes (h : Q.Irreducible) (lo : U ≠ ⊥) (hi : U ≠ ⊤) :
    ∃ (g : Q.G) (x : Q.X), x ∈ U ∧ g • x ∉ U := by
  by_contra! d
  exact h ⟨U,(fun g x hx => d g.val x hx),lo,hi⟩

end QIso.Tensor.Problem
