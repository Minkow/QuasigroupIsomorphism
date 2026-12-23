import Quasigroup.CompanionBlocks
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.OrderOfElement

/-! Remove the p-part of the order by a power of p. This preserves
the two polynomial identities even in the inseparable cases. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
universe u v w
variable {R : Type u} [Ring R]

theorem remove (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G] (g : G) :
    ∃ e, p.Coprime (orderOf (g^(p^e))) := by
  obtain ⟨e,m,h,z⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p
    (Fact.out : p.Prime).ne_one
  exact ⟨e,Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one
    (by rw [← pow_mul,← z,pow_orderOf_eq_one])) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h)⟩

namespace Shape
variable (a : Shape)

theorem companion_unit (K : Type u) [CommRing K] :
    IsUnit (companion K a) := by
  rw [Matrix.isUnit_iff_isUnit_det,companion_det]
  exact isUnit_one

theorem tame (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p] :
    ∃ e, ∃ A : (Matrix (Fin a.size) (Fin a.size) K)ˣ,
      A.val = (companion K a)^(p^e) ∧ A.val.det = 1 ∧ a.forward A.val = 0 ∧
      a.backward (A⁻¹).val = 0 ∧ p.Coprime (orderOf A) := by
  letI : Nonempty (Fin a.size) := ⟨⟨0,by cases a <;> decide⟩⟩
  letI : Finite (Matrix (Fin a.size) (Fin a.size) K)ˣ := Finite.of_injective
    (fun A i j => A.val i j) (fun _ _ h => Units.ext (Matrix.ext (fun i j => congrFun (congrFun h i) j)))
  obtain ⟨B,h⟩ := a.companion_unit K
  obtain ⟨e,t⟩ := remove p B
  let A := B^(p^e)
  have z : A.val = (companion K a)^(p^e) := by rw [← h]; rfl
  have eq : a.forward A.val = 0 := z.symm ▸ a.retained _ p e (companion_equation K a)
  refine ⟨e,A,z,by rw [z,Matrix.det_pow,companion_det,one_pow],eq,?_,t⟩
  rw [a.reciprocal (A⁻¹).val (y := A.val) A.inv_val,eq,mul_zero]

end Shape
end QIso.BlockTest
