import Supplement.PermutationSection

/-!
# Recovering the fully deleted module from a permutation constituent
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module Moving
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type w} [Field K] [Module K V] {I : Type t} [Fintype I]
  {ρ : G →* AddAut V} {σ : G →* Equiv.Perm I} {U : Submodule K (I → K)}
  {π : U →ₗ[K] V}

theorem Section.model (s : Section ρ σ U π) (q : Quasi G) (faith : Function.Injective ρ)
    (d : Dense ρ K) (dim : 35 < finrank K V) : ∃ F : Aug K I →ₗ[K] V, Model ρ F := by
  have mv := moves q faith
  have le := s.aug_le dim d mv
  let F := π.comp (Submodule.inclusion le)
  have eq (g : G) : Induces F (ρ g) (σ g) := by
    intro x
    obtain ⟨y,hy,t⟩ := s.act g (Submodule.inclusion le x)
    have u : Submodule.inclusion le (permute (σ g) x) = y := Subtype.ext (funext hy).symm
    exact (congrArg π u).trans t
  have ev (τ : Equiv.Perm I) (h : τ.sign = 1) : ∃ g, Induces F (ρ g) τ := by
    obtain ⟨g,rfl⟩ := s.even (Equiv.Perm.mem_alternatingGroup.mpr h)
    exact ⟨g,eq g⟩
  have stable (g : G) : ∀ v ∈ (LinearMap.range F).toAddSubgroup, ρ g v ∈ (LinearMap.range F).toAddSubgroup := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,eq g x⟩
  obtain ⟨z,_,nz⟩ := s.nonzero mv
  have onto : Function.Surjective F :=
    d.spans (LinearMap.range F).toAddSubgroup stable (x := F z) ⟨z,rfl⟩ nz
  refine ⟨F,s.letters dim,onto,?_,fun g => ⟨_,eq g⟩,ev⟩
  intro x
  refine ⟨?_,s.constants d mv (Submodule.inclusion le x)⟩
  intro hx i j
  by_contra ne
  have inv : Invariant (LinearMap.ker F) := by
    intro τ h y hy
    obtain ⟨g,t⟩ := ev τ h
    rw [LinearMap.mem_ker,t,LinearMap.mem_ker.mp hy,map_zero]
  have top := large_subspace (s.letters dim) inv (x := x) (LinearMap.mem_ker.mpr hx) ne
  exact nz (LinearMap.mem_ker.mp (show z ∈ LinearMap.ker F by rw [top]; trivial))

end QIso.Supplement.Deletion
