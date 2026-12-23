import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Transvection
import Quasigroup.NormalWitness

/-! Two opposite crossing shears produce one noncentral shear on
the untouched indices. The same assertion applies through any
faithful special linear Levi embedding. -/
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix Subgroup
universe u v w
variable {K : Type u} [CommRing K] {N : Type v} [Fintype N] [DecidableEq N]
    {G : Type w} [Group G] {L R : Subgroup G} {i j k : N}

def move (K : Type u) [CommRing K] (h : i ≠ j) (c : K := 1) : SpecialLinearGroup N K :=
  ⟨transvection i j c,det_transvection_of_ne _ _ h _⟩

theorem across (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    ⁅move K ik a,move K kj b⁆ = move K ij (a*b) := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,move,transvection,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ kj.symm,single_mul_single_of_ne _ _ _ _ ij.symm,
    add_zero]
  abel

theorem opposite [Nontrivial K] (h : i ≠ j) :
    move K h 1 * move K h.symm 1 ≠ move K h.symm 1 * move K h 1 := by
  intro e
  have t : (transvection i j (1:K) * transvection j i (1:K) : Matrix N N K) i i =
      (transvection j i (1:K) * transvection i j (1:K) : Matrix N N K) i i :=
    congrArg (fun a => (a : SpecialLinearGroup N K).val i i) e
  simp [transvection,Matrix.add_mul,Matrix.mul_add,Matrix.single_mul_single_same,
    h.symm] at t

theorem crossing_witness [Nontrivial K] (φ : SpecialLinearGroup N K →* G)
    (faith : Function.Injective φ) (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (inside : φ (move K ij 1) ∈ L) (back : φ (move K ij.symm 1) ∈ L)
    (u : φ (move K ik 1) ∈ R) (v : φ (move K kj 1) ∈ R) :
    ∃ t : L, t ∉ center L ∧ t.val ∈ R := by
  refine ⟨⟨_,inside⟩,?_,?_⟩
  · intro c
    have t := mem_center_iff.mp c ⟨_,back⟩
    have e : φ (move K ij 1) * φ (move K ij.symm 1) =
        φ (move K ij.symm 1) * φ (move K ij 1) := congrArg Subtype.val t.symm
    rw [← map_mul,← map_mul] at e
    exact opposite ij (faith e)
  have e := congrArg φ (across ij ik kj (1:K) 1)
  rw [one_mul,map_commutatorElement] at e
  change φ (move K ij 1) ∈ R
  rw [← e,commutatorElement_def]
  exact R.mul_mem (R.mul_mem (R.mul_mem u v) (R.inv_mem u)) (R.inv_mem v)

end QIso.BlockTest
