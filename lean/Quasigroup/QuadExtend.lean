import Quasigroup.CyclicDual
import Quasigroup.Bilinear

/-! Every character on a subgroup of a finite abelian group extends. One swap of the sums avoids a decomposition into primary factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]

theorem extend_char (j : G →+ H) (i : Function.Injective j) (ξ : Dual G) :
    ∃ χ : Dual H, χ.compAddMonoidHom j = ξ := by
  by_contra! h
  have a (χ : Dual H) : ∑ x, χ (j x) * conj (ξ x) = 0 := by
    have e := AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (h χ))
    simpa only [sub_char,AddChar.compAddMonoidHom_apply] using e
  have b : ∑ χ : Dual H, ∑ x, χ (j x) * conj (ξ x) = 0 :=
    sum_eq_zero fun χ _ => a χ
  have e (x : G) : j x = 0 ↔ x = 0 := by rw [← map_zero j,i.eq_iff]
  rw [sum_comm] at b
  simp only [← sum_mul,AddChar.sum_apply_eq_ite,e,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,AddChar.map_zero_eq_one,map_one,mul_one] at b
  exact (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := H)).ne') b

theorem detect (j : G →+ H) (i : Function.Injective j) (ξ : Dual G) :
    ∃ χ : Dual H, ∀ x, χ (j x) = ξ x := by
  obtain ⟨χ,h⟩ := extend_char j i ξ
  exact ⟨χ,fun x => congrArg (fun u : Dual G => u x) h⟩

end QIso.Fourier

