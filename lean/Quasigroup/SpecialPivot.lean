import Quasigroup.SpecialBracket
import Quasigroup.SpecialSpread

/-! A row shear fixing its own axis is trivial inside a proper normal subgroup. -/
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
theorem row_eq (hx : x ∈ M) (r : Row i x) (fixed : x • axis K i = axis K i) :
    x = 1 := by
  apply columns
  intro j
  rw [one_smul]
  by_cases ij : i = j
  · subst j
    exact fixed
  have hz : x.val i j = 0 := by
    by_contra ne
    obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 big i j i j
    apply proper
    apply spread big ki.symm
    intro a
    have t := left hx (move K kj.symm (a/x.val i j))
    rwa [r.bracket ij ki.symm kj.symm,div_mul_cancel₀ _ ne] at t
  rw [r.hit ij,hz,Pi.single_zero,add_zero]

end QIso.Special

