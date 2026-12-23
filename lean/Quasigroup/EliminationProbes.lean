import Quasigroup.EliminationIntertwine

/-! All tests come from one linear system on generators. Leaving zero or
redundant columns in the list costs at most the full Hom-space dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Elimination
open Gluing Gluing.Patch Short Tensor Module
universe u v w t i r
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    {n : ℕ} (e : W ≃ₗ[ZMod p] (Fin n → ZMod p))
    (P : Patch G M) (S : List G) (θ : M →+ W)

variable [Module (ZMod p) M]

    (q : (M →ₗ[ZMod p] W) ≃ₗ[ZMod p] (Fin n → ZMod p))

def probes := spanningList q q S (defect p M W)

theorem probe_count : (probes S q).length = n :=
  spanning_count q q S _

def probe (i : Fin n) := (probes S q).get (i.cast (probe_count S q).symm)

theorem probe_mem (i : Fin n) : probe S q i ∈ probes S q := List.get_mem _ _

theorem probe_onto (f : M →ₗ[ZMod p] W) (m : f ∈ probes S q) : ∃ i, probe S q i = f := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨j.cast (probe_count S q),by simp [probe]⟩

variable (gen : groupOf S = ⊤)
include gen

theorem complete (f : M →ₗ[ZMod p] W) :
    f ∈ Submodule.span (ZMod p) {f | f ∈ probes S q} ↔ Equivariant G f :=
  (spanning_iff q q S (defect p M W) f).trans (defect_all S f gen)

theorem acts (i : Fin n) : Equivariant G (probe S q i) :=
  (complete S q gen _).mp (Submodule.subset_span (probe_mem S q i))

theorem common (x : M) :
    (∀ i, probe S q i x = 0) ↔ ∀ f : M →ₗ[ZMod p] W, Equivariant G f → f x = 0 := by
  constructor
  · intro h f u
    have a := (complete S q gen f).mpr u
    clear u
    induction a using Submodule.span_induction with
    | mem v m =>
      obtain ⟨i,rfl⟩ := probe_onto S q _ m
      exact h i
    | zero => rfl
    | add x y _ _ a b => rw [LinearMap.add_apply,a,b,zero_add]
    | smul c x _ a => rw [LinearMap.smul_apply,a,smul_zero]
  exact fun h i => h _ (acts S q gen i)

end QIso.Elimination
