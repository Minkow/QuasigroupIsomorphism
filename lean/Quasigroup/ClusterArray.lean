import Quasigroup.ClusterVolume

/-! No scalar structure is needed on the input. Test a coefficient array by one homomorphism from the product of the input groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {I : Type w} [Fintype I] {J : Type t} [Fintype J]
  {K : Type s} [Field K] [Module K Y]
  {B : I → X →+ Y} {R : ℕ}

abbrev combo (K : Type*) [Field K] [Module K Y] (B : I → X →+ Y) :=
  Fintype.linearCombination K B

def Strong (K : Type*) [Field K] [Module K Y] (B : I → X →+ Y) (R : ℕ) :=
  ∀ a : I → K, a ≠ 0 → R < volume (combo K B a)

theorem evaluate (B : I → X →+ Y) (a : I → K) (x : X) :
    combo K B a x = ∑ i, a i • B i x := by
  rw [combo,Fintype.linearCombination_apply]
  exact map_sum (AddMonoidHom.eval x) _ _

def test (B : I → X →+ Y) (c : J → I → K) : (J → X) →+ Y :=
  AddMonoidHom.mk' (fun x => ∑ j, combo K B (c j) (x j)) (by
    intro x y
    simp only [Pi.add_apply,map_add,sum_add_distrib])

theorem one_column (B : I → X →+ Y) (c : J → I → K) (j : J) :
    (combo K B (c j)).range ≤ (test B c).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨Pi.single j x,?_⟩
  change (∑ k, combo K B (c k) ((Pi.single j x : J → X) k)) = _
  rw [Fintype.sum_eq_single j,Pi.single_eq_same]
  intro k h
  rw [Pi.single_eq_of_ne h,map_zero]

variable [Fintype X]

theorem detectable (large : Strong K B R) (c : J → I → K) (h : c ≠ 0) :
    R < volume (test B c) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  haveI : Finite (test B c).range := Set.finite_range _ |>.to_subtype
  exact (large _ hj).trans_le (AddSubgroup.card_le_of_le (one_column B c j))

theorem rows [Fintype K] (large : Strong K B R)
    (room : Fintype.card K^(Fintype.card I * Fintype.card J) ≤ R) :
    ∃ x : J → X, ∀ c : J → I → K, test B c x = 0 → c = 0 := by
  apply avoids
  intro c hc
  rw [Fintype.card_fun,Fintype.card_fun,← pow_mul]
  exact room.trans (detectable large c hc).le

end QIso.Cluster

