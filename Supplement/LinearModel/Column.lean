import Supplement.LinearModel.Orientation

/-!
# A vector supported at one coordinate

An ordered product of two consecutive displacements is fixed by
every root whose column is not the initial row. Moving such a vector
along another root gives the corresponding property at the new row.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V}

def Column (R : SpecialLinearGroup N K →* Ops V) (i : N) (v : V) : Prop :=
  ∀ ⦃r s : N⦄ (rs : r ≠ s), s ≠ i → ∀ c : K, dx R rs c v = 0

theorem Forward.column (z : ParallelZero R) (h : Forward R) :
    ∃ (i : N) (v : V), v ≠ 0 ∧ Column R i v := by
  obtain ⟨i,j,k,ij,jk,ik,a,b,v,n⟩ := h
  refine ⟨i,_,n,?_⟩
  intro r s rs si c
  by_cases t : r = j
  · subst r
    have w := z.chain ij rs si.symm a c (dx R jk b v)
    rw [z.kill rs jk jk rs.symm,z.kill si.symm jk ik rs.symm,map_zero,zero_add] at w
    exact w.symm
  exact z.kill rs ij t si c a _

namespace Column
variable {v : V} (x : Column R i v) (z : ParallelZero R)
include x z

theorem transport (ji : j ≠ i) (a : K) : Column R j (dx R ji a v) := by
  intro r s rs sj b
  by_cases t : r = i
  · subst r
    have w := z.chain ji rs sj.symm a b v
    rw [x rs rs.symm,x sj.symm rs.symm,map_zero,zero_add] at w
    exact w.symm
  exact z.kill rs ji t sj b a _

theorem compose (ki : k ≠ i) (kj : k ≠ j) (ji : j ≠ i) (a b : K) :
    dx R kj a (dx R ji b v) = dx R ki (a*b) v := by
  rw [z.chain kj ji ki,x kj ji,map_zero,add_zero]

theorem change (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) (a b : K) :
    dx R ji.symm a (dx R ji b v) = dx R ki.symm (a*b) (dx R ki 1 v) := by
  have e := x.compose z ji jk ki b 1
  rw [mul_one] at e
  rw [←e,z.chain ji.symm jk ki.symm,(x.transport z ki 1) ji.symm jk,map_zero,add_zero]

end Column
end QIso.Supplement.LinearModel
