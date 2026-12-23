import Quasigroup.SupportedBlocks

/-! An arbitrary permuted direct decomposition into equally sized
nonzero blocks is enough. No coordinates or block data are supplied
to the actual search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan
open Module Gluing Short
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  {I : Type w} {D : Type r} [AddCommGroup D] [Module (ZMod p) D]
  (e : V ≃ₗ[ZMod p] (I → D))

def Permutes (H : Subgroup G) := ∀ g ∈ H, ∃ σ : Equiv.Perm I,
  ∀ (x : V) i, (∀ j, j ≠ i → e x j = 0) → ∀ j, j ≠ σ i → e (g • x) j = 0

variable [Fintype I] {H : Subgroup G}
def component (x : V) (i : I) := e.symm (Pi.single i (e x i))

omit [Fintype I] in
theorem support_component (x : V) (i j : I) (ne : j ≠ i) :
    e (component e x i) j = 0 := by rw [component,e.apply_symm_apply,Pi.single_eq_of_ne ne]

theorem recover_components (x : V) : ∑ i, component e x i = x := by
  apply e.injective
  rw [map_sum]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [component,e.apply_symm_apply,Pi.single_eq_same]
  · exact fun j _ hj => support_component e x _ _ (Ne.symm hj)
  simp

theorem transfers (perm : Permutes e H) {g : G} (hg : g ∈ H) :
    ∃ σ : Equiv.Perm I, ∀ (x : V) i, e (g • x) (σ i) = 0 ↔ e x i = 0 := by
  obtain ⟨σ,h⟩ := perm g hg
  refine ⟨σ,?_⟩
  intro x i
  have aux (j : I) := h _ j (support_component e x j)
  have read : e (g • x) (σ i) = e (g • component e x i) (σ i) := by
    conv_lhs => rw [← recover_components e x]
    rw [Finset.smul_sum,map_sum,Finset.sum_apply,Finset.sum_eq_single i]
    · exact fun j _ ne => aux j _ (σ.injective.ne (Ne.symm ne))
    simp
  rw [read]
  constructor
  · intro zero
    have hz : g • component e x i = 0 := by
      apply e.injective
      rw [map_zero]
      funext j
      by_cases t : j = σ i
      · rw [t]; exact zero
      exact aux i j t
    have t := congrArg (fun v => e v i) (show component e x i = 0 by rwa [smul_eq_zero_iff_eq] at hz)
    simpa only [component,e.apply_symm_apply,Pi.single_eq_same,map_zero,Pi.zero_apply] using t
  intro z
  rw [component,z,Pi.single_zero,map_zero,smul_zero,map_zero,Pi.zero_apply]

variable [Nontrivial I] [Nontrivial D] [FiniteDimensional (ZMod p) D]
  [Fintype V]

include e in
theorem imprimitive (perm : Permutes e H) :
    ∃ (x : V) (U : Submodule (ZMod p) V), Balanced p ↥(H ⊓ stabilizes x) U := by
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset I)) (n := Fintype.card I/2) (by rw [Finset.card_univ]; omega)
  obtain ⟨d,hd⟩ := exists_ne (0:D)
  let x := e.symm (fun i => if i ∈ A then d else 0)
  have marks (i : I) : e x i = 0 ↔ i ∉ A := by simp [x,hd]
  let U := (support (ZMod p) D A).comap e.toLinearMap
  refine ⟨x,U,?_,?_⟩
  · intro g v hv
    obtain ⟨σ,t⟩ := transfers e perm g.property.1
    have fix : g.val • x = x := g.property.2
    intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    have outside : j ∉ A := (marks j).mp ((t x j).mp (by rw [fix]; exact (marks _).mpr hi))
    exact (t v j).mpr (hv j outside)
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have v := e.finrank_eq.trans (all_rank (I := I) (ZMod p) D)
  have dU : finrank (ZMod p) U = A.card * finrank (ZMod p) D :=
    (transport A e).finrank_eq.trans (support_rank _ _ _)
  have b := Fintype.one_lt_card (α := I)
  have lo := Nat.mul_le_mul_right (finrank (ZMod p) D) (show Fintype.card I ≤ 4*A.card by omega)
  have hi := Nat.mul_le_mul_right (finrank (ZMod p) D) (show 4*A.card ≤ 3*Fintype.card I by omega)
  rw [mul_assoc] at lo
  rw [mul_assoc,mul_assoc] at hi
  have eq := U.finrank_quotient_add_finrank
  omega

variable [DecidableEq V]
theorem block_success (S : List G) (perm : Permutes e (groupOf S)) {L : List V}
    (all : ∀ x, x ∈ L) : (search S L).isSome = true :=
  (search_iff S p all).mpr (imprimitive e perm)

end QIso.CyclicScan
