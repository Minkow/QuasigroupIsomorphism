import Quasigroup.CarryBudget
import Quasigroup.SweepInheritance

/-! Pulling a system of witnesses back to an embedded subgroup enlarges neither its order nor the kernel cap. The argument also works for interim product layers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {U : Type u} [Group U]
namespace Cover
variable (d : Cover G Γ) (π : U →* G) (e : Cover U Λ)

def parent : (d.pull π).joint →* d.joint :=
  ((π.prodMap (MonoidHom.id Γ)).comp (d.pull π).joint.subtype).codRestrict _ fun x =>
    x.property

variable (inj : Function.Injective π)
include inj

theorem parent_injective : Function.Injective (d.parent π) := by
  intro x y h
  have e : (π x.val.1,x.val.2) = (π y.val.1,y.val.2) := congrArg Subtype.val h
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact Subtype.ext (Prod.ext (inj a) b)

theorem bits_pull [Finite G] [Finite Γ] : bits (d.pull π).joint ≤ bits d.joint :=
  bits_mono _ (d.parent_injective π inj)

theorem bounded (a : Cap d.silent b) : Cap (d.pull π).matrices.ker b := by
  apply (d.pull π).kernel
  apply d.pull_cap π a
  haveI : Subsingleton π.ker := by
    constructor
    intro x y
    exact Subtype.ext (inj ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm))
  exact Cap.soluble

end Cover

end QIso.Carry

