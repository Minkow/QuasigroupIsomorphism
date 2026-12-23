import Quasigroup.RectanglePolar

/-! The kernel after restriction is computed in ambient coordinates.
In particular a hyperplane defined by a nonzero functional has a one-dimensional annihilator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

def cut (D : Submodule K V) (b : V →ₗ[K] Dual K V) : D →ₗ[K] Dual K D :=
  D.dualRestrict.comp (b.domRestrict D)

theorem ker_test {b : D →ₗ[K] Dual K V} :
    x ∈ (LinearMap.ker (D.dualRestrict.comp b)).map D.subtype ↔
      ∃ m : x ∈ D, b ⟨x,m⟩ ∈ D.dualAnnihilator := by
  constructor
  · rintro ⟨⟨y,h⟩,a,rfl⟩
    exact ⟨h,a⟩
  rintro ⟨m,a⟩
  exact ⟨⟨x,m⟩,a,rfl⟩

theorem cut_test :
    x ∈ (LinearMap.ker (cut D B)).map D.subtype ↔ x ∈ D ∧ B x ∈ D.dualAnnihilator := by
  rw [cut,ker_test]
  exact ⟨fun ⟨m,e⟩ => ⟨m,e⟩,fun ⟨m,e⟩ => ⟨m,e⟩⟩

variable [FiniteDimensional K V]

theorem linear_ker {f : Dual K V} (h : f ≠ 0) :
    (LinearMap.ker f).dualAnnihilator = span K {f} := by
  have le : span K {f} ≤ (LinearMap.ker f).dualAnnihilator :=
    span_le.mpr (Set.singleton_subset_iff.mpr ((mem_dualAnnihilator _).mpr (fun _ m => m)))
  apply (eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_singleton h]
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker f)
  have t := Dual.finrank_ker_add_one_of_ne_zero h
  omega

theorem adjoin {x : V} (out : x ∉ D) : finrank K ↥(D ⊔ span K {x}) = finrank K D + 1 := by
  have d : Disjoint D (span K {x}) := disjoint_span_singleton.mpr (fun h => (out h).elim)
  have t := finrank_sup_add_finrank_inf_eq D (span K {x})
  have ne : x ≠ 0 := fun e => out (e ▸ D.zero_mem)
  rwa [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton ne] at t

end QIso.Parity
