import Quasigroup.SpecialFixed
import Quasigroup.SpecialPivot

/-! A fixed coordinate vector forces triviality in a proper normal subgroup. -/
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

variable (big : 5 ≤ Fintype.card I) [nM : M.Normal] (proper : M ≠ ⊤)

include big proper in
theorem anchor (hx : x ∈ M) (fixed : x • axis K i = axis K i) : x = 1 := by
  refine row_eq big proper hx ?_ fixed
  intro v j ji
  have c := row_eq big proper (left hx (move K ji.symm 1)) (row_of_fixed fixed ji.symm 1)
    (both fixed (single_fixed ji.symm 1))
  have k := congrArg (fun g : SpecialLinearGroup I K => g • v)
    (commutatorElement_eq_one_iff_mul_comm.mp c)
  dsimp only at k
  rw [MulAction.mul_smul,MulAction.mul_smul,difference fixed ji.symm 1,action] at k
  have e := congrFun (add_left_cancel k) i
  simpa [Pi.smul_apply,axis] using e.symm

include big proper in
theorem shifted (hx : x ∈ M) (y : SpecialLinearGroup I K) (i : I)
    (h : x • (y • axis K i) = y • axis K i) : x = 1 := by
  have p := nM.conj_mem _ hx y⁻¹
  rw [inv_inv] at p
  have k := anchor big proper p (i := i) (by
    rw [MulAction.mul_smul,MulAction.mul_smul,h,inv_smul_smul])
  calc
    x = y * (y⁻¹*x*y) * y⁻¹ := by group
    _ = 1 := by rw [k,mul_one,mul_inv_cancel]

end QIso.Special

