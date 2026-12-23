import Quasigroup.SamplerTables

/-! Any point outside a subgroup is detected by a single residue coordinate. It is enough to take the group order as modulus. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
open Fourier Fourier.Greedy Shifts
variable {X : Type u} [AddCommGroup X] [DecidableEq X] {m : ℕ} [NeZero m]

variable [Fintype X] [Module (ZMod m) X]

omit [DecidableEq X] in
theorem distinguish {H : AddSubgroup X} {x : X} (h : x ∉ H) :
    ∃ f : X →+ ZMod m, H ≤ f.ker ∧ f x ≠ 0 := by
  let q := QuotientAddGroup.mk' H
  have hx : q x ≠ 0 := fun e => h ((QuotientAddGroup.eq_zero_iff _).mp e)
  have sep : ∃ χ : Dual (X ⧸ H), χ (q x) ≠ χ 0 := by
    by_contra! j
    apply hx
    apply AddChar.doubleDualEmb_injective
    ext χ
    exact j χ
  obtain ⟨χ,v⟩ := sep
  let ξ := χ.compAddMonoidHom q
  refine ⟨row m ξ,?_,?_⟩
  · intro y hy
    rw [AddMonoidHom.mem_ker,← primitive_faithful,eval_row]
    change χ (q y) = 1
    rw [show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,AddChar.map_zero_eq_one]
  intro z
  apply v
  change ξ x = χ 0
  rw [← eval_row (n := m),z,AddChar.map_zero_eq_one,AddChar.map_zero_eq_one]

omit [DecidableEq X] in
theorem narrow {H U : AddSubgroup X} (h : H < U) :
    ∃ f : X →+ ZMod m, H ≤ U ⊓ f.ker ∧ 2*Nat.card ↥(U ⊓ f.ker) ≤ Nat.card U := by
  have hh : ¬ (U : Set X) ⊆ H := h.not_ge
  obtain ⟨x,hx,hz⟩ := Set.not_subset.mp hh
  obtain ⟨f,le,ne⟩ := distinguish (m := m) hz
  exact ⟨f,le_inf h.le le,Predictor.doubles
    (lt_of_le_not_ge inf_le_left (fun e => ne (e hx).2))⟩

omit [DecidableEq X] [NeZero m] [Module (ZMod m) X] in
theorem annihilates (x : X) : Fintype.card X • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card

end QIso.Sampler

