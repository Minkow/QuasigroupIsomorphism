import Quasigroup.SpecialCentral
import Quasigroup.SpecialCriterion

/-! Quasisimplicity over arbitrary fields. Dimension at least five permits one proof without small-rank exceptions. -/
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

include big in
theorem quasi (K : Type u) [Field K] : Moving.Quasi (SpecialLinearGroup I K) :=
  ⟨derived big K,simple_center (proper_center big K) (fun _ _ h => central big h)⟩

theorem central_sign (K : Type u) [Field K] [Fact (Even (Fintype.card I))] :
    (-1 : SpecialLinearGroup I K) ∈ center (SpecialLinearGroup I K) := by
  apply mem_center_iff.mpr
  intro g
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one,mul_neg,neg_mul,Matrix.mul_one,Matrix.one_mul]

theorem sign_ne_one [Fact (Even (Fintype.card I))] (i : I) (h : (-1 : K) ≠ 1) :
    (-1 : SpecialLinearGroup I K) ≠ 1 := by
  intro eq
  have c := congrArg (fun g : SpecialLinearGroup I K => g.val i i) eq
  apply h
  simpa using c

end QIso.Special

