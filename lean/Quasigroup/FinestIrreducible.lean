import Quasigroup.FinestReturn

/-! An invariant subspace in one block gives an invariant product of its translates. Thus every block stabilizer acts irreducibly. -/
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

theorem local_irr (i : I) (irr : ¬ Reducible (⊤ : Subgroup G) p V) :
    letI := localAction b perm i
    ¬ Reducible (⊤ : Subgroup (stay b perm i)) p U := by
  letI := localAction b perm i
  rintro ⟨D,h,nonzero,small⟩
  let t := chart b perm irr i
  let W := (Submodule.pi Set.univ (fun _ : I => D)).comap t.toLinearMap
  have mem (x : V) : x ∈ W ↔ ∀ j, t x j ∈ D :=
    ⟨fun m j => m j (Set.mem_univ j),fun m j _ => m j⟩
  apply irr
  refine ⟨W,?_,?_,?_⟩
  · intro g x hx
    apply (mem _).mpr
    intro k
    obtain ⟨j,rfl⟩ := (action b perm g.val).surjective k
    change chart b perm irr i (g.val • x) _ ∈ D
    rw [transport]
    exact h ⟨loop b perm irr i g.val j,mem_top _⟩ _ ((mem _).mp hx j)
  · intro eq
    apply nonzero
    apply bot_unique
    intro x hx
    have a : t.symm (fun _ => x) ∈ W :=
      (mem _).mpr (fun j => by rw [t.apply_symm_apply]; exact hx)
    rw [eq,Submodule.mem_bot,t.symm_apply_eq,map_zero] at a
    rw [Submodule.mem_bot]
    exact congrFun a i
  intro eq
  apply small
  apply top_unique
  intro x _
  have a := (mem (t.symm (fun _ => x))).mp (eq.symm ▸ Submodule.mem_top) i
  rwa [t.apply_symm_apply] at a

end QIso.Finest

