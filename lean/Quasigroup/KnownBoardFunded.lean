import Quasigroup.KnownBoardPrice
import Quasigroup.CarryDispatch

/-! The same witness controls the order and the mass of the hidden kernel. Both inequalities survive restriction to any embedded subgroup. -/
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

def Funded (G : Type u) [Group G] [Finite G] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) :=
  ∃ D : Cover G (space l).T, bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n ∧
    xi D.matrices.ker ≤ allowance n c ε ∧ AxisLift.Encoded D

variable [Finite G] {U : Type u} [Group U] [Finite U]

theorem Funded.restrict (h : Funded G l n c ε) (π : U →* G) (inj : Function.Injective π) :
    Funded U l n c ε := by
  obtain ⟨D,size,mass,enc⟩ := h
  refine ⟨D.pull π,(D.bits_pull π inj).trans size,?_,enc.pull π⟩
  let f : (D.pull π).matrices.ker →* D.matrices.ker :=
    ((D.parent π).comp (D.pull π).matrices.ker.subtype).codRestrict _ (fun x => x.property)
  have i : Function.Injective f := fun _ _ e => Subtype.ext
    (D.parent_injective π inj (congrArg Subtype.val e))
  exact (xi_injective f i).trans mass

theorem Funded.minimal [Subsingleton G] (w : Window n c ε) : Funded G l n c ε := by
  let D : Cover G (space l).T := ⟨⊥,fun x => ⟨1,by
    simpa only [Subsingleton.elim x 1] using
      (Subgroup.one_mem (⊥ : Subgroup (G × (space l).T)))⟩⟩
  haveI : Subsingleton D.joint := by
    change Subsingleton ↥(⊥ : Subgroup (G × (space l).T))
    infer_instance
  have z : 0 ≤ Real.logb 2 n := le_trans zero_le_one (Entropy.Window.lg_ge w.big)
  have sz : bits D.joint = 0 := by simp [bits]
  refine ⟨D,sz.trans_le (by positivity),?_,AxisLift.Encoded.bot rfl⟩
  refine (xi_subgroup D.matrices.ker).trans ((xi_le_bits D.joint).trans (sz.trans_le ?_))
  have h := linear_pos (c:ℝ)
  unfold allowance factor tableConstant
  positivity

end QIso.KnownBoard

