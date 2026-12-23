import Quasigroup.FinestMove

/-! A permuted direct decomposition of an irreducible module has a single block orbit. The vectors vanishing on any orbit form an invariant subspace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {I : Type v} [Fintype I]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
  {U : Type v} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
  (b : V ≃ₗ[ZMod p] (I → U)) (perm : Permutes b (⊤ : Subgroup G))

variable (irr : ¬ Reducible (⊤ : Subgroup G) p V)

def vanishing (i : I) : Submodule (ZMod p) V where
  carrier := {x | ∀ g : G, b x (action b perm g i) = 0}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro x y hx hy g
    rw [map_add,Pi.add_apply,hx g,hy g,zero_add]
  smul_mem' := by
    intro a x hx g
    rw [map_smul,Pi.smul_apply,hx g,smul_zero]

theorem proper (i : I) : vanishing b perm i ≠ ⊤ := by
  intro h
  obtain ⟨z,hz⟩ := exists_ne (0 : U)
  obtain ⟨v,hv⟩ := onto b i z
  have t : v ∈ vanishing b perm i := h.symm ▸ Submodule.mem_top
  have e := t (1 : G)
  rw [map_one,Equiv.Perm.one_apply,hv] at e
  exact hz e

theorem stable (i : I) (g : G) (x : V) (hx : x ∈ vanishing b perm i) :
    g • x ∈ vanishing b perm i := by
  intro t
  have u := (zero b perm g x (action b perm (g⁻¹*t) i)).mpr (hx (g⁻¹*t))
  rwa [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel_left] at u

include irr in
theorem transitive (i j : I) : ∃ g, action b perm g i = j := by
  by_contra! ne
  apply irr
  refine ⟨vanishing b perm i,fun g => stable b perm i g.val,?_,proper b perm i⟩
  intro h
  obtain ⟨z,hz⟩ := exists_ne (0 : U)
  let x := b.symm (Pi.single j z)
  have a : x ∈ vanishing b perm i := by
    intro g
    rw [show x = b.symm (Pi.single j z) from rfl,b.apply_symm_apply,Pi.single_eq_of_ne (ne g)]
  rw [h,Submodule.mem_bot] at a
  have e : b x j = z := by rw [show x = b.symm (Pi.single j z) from rfl,b.apply_symm_apply,Pi.single_eq_same]
  rw [a,map_zero,Pi.zero_apply] at e
  exact hz e.symm

end QIso.Finest

