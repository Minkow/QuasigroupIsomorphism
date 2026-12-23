import Quasigroup.NaturalRoot

/-! An additive map commuting with all off-diagonal transvections is multiplication by one scalar. The all-ones vector reads every diagonal entry, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

variable {ρ} (full : Full ρ) (f : (I → K) →+ (I → K))
    (central : ∀ g x, f (ρ g *ᵥ x) = ρ g *ᵥ f x)
include full central

theorem single {i j : I} (n : i ≠ j) (t : K) (x : I → K) :
    f (Pi.single i (t*x j)) = Pi.single i (t*f x j) := by
  obtain ⟨g,e⟩ := full i j n t
  have z := central g x
  rw [e] at z
  have a (v : I → K) : transvection i j t *ᵥ v = v + Pi.single i (t*v j) :=
    (pos.vec_matrix (shape K) i j t v).symm
  rw [a,a,map_add] at z
  exact add_left_cancel z

variable [Nontrivial I]

theorem diagonal (x : I → K) (j : I) :
    f x j = x j * f 1 j := by
  obtain ⟨i,n⟩ := exists_ne j
  have a := single full f central n 1 x
  have b := single full f central n (x j) 1
  rw [one_mul,one_mul] at a
  rw [Pi.one_apply,mul_one] at b
  have e := congrFun (a.symm.trans b) i
  simpa using e

theorem equal (i j : I) : f 1 i = f 1 j := by
  by_cases h : i = j
  · rw [h]
  have a := congrFun (single full f central h 1 1) i
  rw [diagonal full f central] at a
  simpa using a

theorem scalar : ∃ a : K, ∀ x, f x = a • x := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  refine ⟨f 1 i,fun x => funext fun j => ?_⟩
  rw [diagonal full f central,equal full f central j i,Pi.smul_apply,smul_eq_mul,mul_comm]

end QIso.Twins.Natural
