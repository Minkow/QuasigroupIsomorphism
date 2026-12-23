import Quasigroup.DeletedContrast
import Quasigroup.DeletedPlateau

/-! The marked stabilizer in a full alternating subgroup has a
single small ambient space containing every submodule of rank below the
number of marked letters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short Finset
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]
  {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} {W : Submodule (ZMod p) V}
  {A : Finset I} {i j k l : I} {x : Space p I}


variable (d : p ∣ A.card) (rich : Rich H Q)
  (inv : InvariantUnder ↥(H ⊓ stabilizes (Q (mark p A d))) W.toAddSubgroup)

include rich inv in
theorem low_rank (m : Model H Q) (gap : 2*A.card+4 ≤ Fintype.card I)
    (low : finrank (ZMod p) W < A.card) : W ≤ (plateau p A).map Q := by
  intro v hv
  obtain ⟨x,rfl⟩ := m.onto v
  refine ⟨x,?_,rfl⟩
  intro i a j b
  by_contra neq
  have ij : i ≠ j := fun e => neq (e ▸ rfl)
  let T := (Aᶜ.erase i).erase j
  have size : A.card+T.card+2 = Fintype.card I := by
    have c := card_erase_add_one (show i ∈ Aᶜ from mem_compl.mpr a)
    have u := card_erase_add_one (show j ∈ Aᶜ.erase i from
      mem_erase.mpr ⟨ij.symm,mem_compl.mpr b⟩)
    rw [card_compl] at c
    unfold T
    omega
  obtain ⟨k,km⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have ck := card_erase_add_one km
  obtain ⟨l,lm⟩ := Finset.card_pos.mp (show 0 < (T.erase k).card by omega)
  have cl := card_erase_add_one lm
  have read (r) (h : r ∈ T) : r ∉ A ∧ r ≠ i ∧ r ≠ j := by
    obtain ⟨rj,t⟩ := mem_erase.mp h
    obtain ⟨ri,t⟩ := mem_erase.mp t
    exact ⟨mem_compl.mp t,ri,rj⟩
  obtain ⟨ka,ki,kj⟩ := read k km
  obtain ⟨la,li,lj⟩ := read l (mem_erase.mp lm).2
  have e := contrast d rich inv m a b ka la ij ki.symm kj.symm li.symm lj.symm hv neq
    ((T.erase k).erase l) (by
      intro r h
      obtain ⟨rl,h⟩ := mem_erase.mp h
      obtain ⟨rk,h⟩ := mem_erase.mp h
      obtain ⟨ra,ri,rj⟩ := read r h
      exact ⟨ra,ri,rj,rk,rl⟩)
  omega

end QIso.CyclicScan.Deleted
