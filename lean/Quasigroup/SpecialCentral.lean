import Quasigroup.SpecialAnchor
import Quasigroup.SpecialPlane

/-! The centrality criterion needs no information about the characteristic or the size of the field. -/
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
theorem central : M ≤ center (SpecialLinearGroup I K) := by
  intro x hx
  have h : centralizer {x} = ⊤ := by
    apply generated
    intro i j ij a
    obtain ⟨y,k,e⟩ := plane big x ij a
    exact mem_centralizer_singleton_iff.mpr
      (commutatorElement_eq_one_iff_mul_comm.mp (shifted big proper (left hx _) y k e)).symm
  apply mem_center_iff.mpr
  intro y
  exact mem_centralizer_singleton_iff.mp (h.symm ▸ mem_top y : y ∈ centralizer {x})

include big in
theorem derived (K : Type u) [Field K] :
    ⁅(⊤ : Subgroup (SpecialLinearGroup I K)),(⊤ : Subgroup (SpecialLinearGroup I K))⁆ = ⊤ := by
  apply generated
  intro i j ij a
  obtain ⟨k,ki,kj,_⟩ := Coefficient.pick4 big i j i j
  rw [←mul_one a,←across ij ki.symm kj]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

include big in
theorem proper_center (K : Type u) [Field K] :
    center (SpecialLinearGroup I K) ≠ ⊤ := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,ij⟩ := exists_pair_ne I
  intro e
  exact opposite (K := K) ij (mem_center_iff.mp (e.symm ▸ mem_top (move K ij.symm 1)) _)

end QIso.Special

