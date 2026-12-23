import Quasigroup.SpecialRows

/-! A single off-diagonal entry of a row element yields every shear in a different column of that row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Matrix BlockTest BlockTest.Standard Subgroup
attribute [local instance] naturalAction
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
  {i j k l : I} {M : Subgroup (SpecialLinearGroup I K)}
  {x y : SpecialLinearGroup I K}

theorem Row.relation (r : Row i x) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : K) :
    x * move K jk a = move K ik (a*x.val i j) * move K jk a * x := by
  apply columns
  intro s
  let v := axis K s
  change (_ : SpecialLinearGroup I K) • v = (_ : SpecialLinearGroup I K) • v
  rw [MulAction.mul_smul,MulAction.mul_smul,MulAction.mul_smul,action,smul_add,on_line,r.hit ij,action,action,
    Pi.add_apply,Pi.single_eq_of_ne jk.symm,r v k ik.symm,add_zero]
  funext n
  by_cases b : n = i
  · subst n
    simp [Pi.add_apply,Pi.smul_apply,axis,ij]
    ring
  by_cases d : n = j
  · subst n
    simp [Pi.add_apply,Pi.smul_apply,axis,Ne.symm ij]
  simp [Pi.add_apply,Pi.smul_apply,axis,b,d]

theorem Row.bracket (r : Row i x) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : K) :
    ⁅x,move K jk a⁆ = move K ik (a*x.val i j) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  exact r.relation ij ik jk a

end QIso.Special

