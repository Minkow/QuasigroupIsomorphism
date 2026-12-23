import Quasigroup.FinestReturn

/-! Refine the blocks equivariantly by transporting the same local decomposition along all transversal elements. The permutation of the refined set is a product shear. -/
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

variable {J D : Type v} [Fintype J] [AddCommGroup D] [Module (ZMod p) D]

def refinement (irr : ¬ Reducible (⊤ : Subgroup G) p V) (i : I)
    (t : U ≃ₗ[ZMod p] (J → D)) : V ≃ₗ[ZMod p] (I × J → D) :=
  ((chart b perm irr i).trans (LinearEquiv.piCongrRight (fun _ => t))).trans
    (LinearEquiv.curry (ZMod p) D I J).symm

omit [Fintype J] in
theorem at_refinement (i : I) (t : U ≃ₗ[ZMod p] (J → D)) (x : V) (j : I) (k : J) :
    refinement b perm irr i t x (j,k) = t (chart b perm irr i x j) k := rfl

theorem lifted (i : I) (t : U ≃ₗ[ZMod p] (J → D)) :
    letI := localAction b perm i
    Permutes t (⊤ : Subgroup (stay b perm i)) →
    Permutes (refinement b perm irr i t) (⊤ : Subgroup G) := by
  letI := localAction b perm i
  intro low g _
  have h (j : I) := transfers t low (mem_top (loop b perm irr i g j))
  let σ := Equiv.prodShear (action b perm g) (fun j => (h j).choose)
  refine ⟨σ,?_⟩
  intro x s a q ne
  obtain ⟨⟨j,k⟩,rfl⟩ := σ.surjective q
  have e := a (j,k) (fun eq => ne (congrArg σ eq))
  rw [at_refinement] at e
  change t (chart b perm irr i (g • x) (action b perm g j)) ((h j).choose k) = 0
  rw [transport]
  exact ((h j).choose_spec _ k).mpr e

end QIso.Finest

