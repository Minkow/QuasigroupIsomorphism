import Quasigroup.KnownBoardSubcover

/-! The refined presentation retains both the absolute order bound and the multiplicity bound for the kernel. There is no need to generate the whole kernel of the projection onto points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable [Finite G] (E : Cover G (space l).T)
    (size : bits E.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi E.matrices.ker ≤ allowance n c ε)

theorem smaller (D : Cover G (space l).T) (le : D.joint ≤ E.joint) :
    bits D.joint ≤ bits E.joint ∧ xi D.matrices.ker ≤ xi E.matrices.ker := by
  refine ⟨bits_mono _ (Subgroup.inclusion_injective le),?_⟩
  let f : D.matrices.ker →* E.matrices.ker :=
    ((Subgroup.inclusion le).comp D.matrices.ker.subtype).codRestrict _ fun x => x.property
  exact xi_injective f (fun _ _ e => Subtype.ext
    (Subgroup.inclusion_injective le (congrArg Subtype.val e)))

variable [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List G) (gen : groupOf S = ⊤) (lift : G → (space l).T)
    (valid : ∀ g ∈ S, (g,lift g) ∈ E.joint)

def refineSupply : Supply G l n c ε :=
  let D := restrict S gen lift
  have a := smaller E D (restrict_le E S gen lift valid)
  present D V ok (internal (pairs S lift)) (restrict_keys S lift)
    (a.1.trans size) (a.2.trans mass)

theorem steps :
    (refineSupply E size mass V ok S gen lift valid).keys.length ≤ S.length := by
  refine (Short.contained (member (restrict S gen lift) V)
    (internal (pairs S lift))).length_le.trans_eq ?_
  simp [Short.internal,pairs]

end QIso.KnownBoard

