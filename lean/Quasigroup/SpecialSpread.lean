import Quasigroup.SpecialRows

/-! One root subgroup in a normal subgroup suffices. Route via a spare index to avoid any restrictions on the target root. -/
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

theorem left (hx : x ∈ M) (y : SpecialLinearGroup I K) : ⁅x,y⁆ ∈ M :=
  commutator_le_left M ⊤ (commutator_mem_commutator hx (mem_top y))

theorem right (x : SpecialLinearGroup I K) (hy : y ∈ M) : ⁅x,y⁆ ∈ M :=
  commutator_le_right ⊤ M (commutator_mem_commutator (mem_top x) hy)

include big nM in
theorem spread (ij : i ≠ j) (root : ∀ a, move K ij a ∈ M) : M = ⊤ := by
  apply generated
  intro k l kl a
  obtain ⟨t,ti,tj,tk,tl⟩ := Coefficient.pick4 big i j k l
  have h := right (move K ti 1) (root a)
  rw [across tj ti ij,one_mul] at h
  have h' : move K tl a ∈ M := by
    by_cases jl : j = l
    · subst l
      exact h
    have c := left h (move K jl 1)
    rwa [across tl tj jl,mul_one] at c
  have c := right (move K tk.symm 1) h'
  rwa [across kl tk.symm tl,one_mul] at c

end QIso.Special

