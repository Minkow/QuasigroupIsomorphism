import Supplement.Alternating.Augmentation
import Supplement.SmallBase

/-!
# Large quasisimple modules with alternating central quotient

The hypotheses concern only the abstract quotient, the size of the
group and the given representation. The letters, the permutation
homomorphism and the map from the augmentation module are outputs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Module Subgroup Moving
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V]
  [Module D V] {σ : G →* Perm I} {ρ : G →* AddAut V}

theorem quotient_cover {l : ℕ} (a : Factors.Alternating (G ⧸ center G) l) :
    ∃ σ : G →* Perm (ULift.{v} (Fin l)), Cover σ ∧ σ.ker = center G := by
  obtain ⟨_,⟨e⟩⟩ := a
  let I := ULift.{v} (Fin l)
  let E : G ⧸ center G ≃* alternatingGroup I := e.trans Equiv.ulift.symm.altCongrHom
  let f := E.toMonoidHom.comp (QuotientGroup.mk' (center G))
  let π := (alternatingGroup I).subtype.comp f
  have onto : Function.Surjective f := E.surjective.comp (QuotientGroup.mk'_surjective _)
  have range : π.range = alternatingGroup I := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      exact (f g).property
    intro y hy
    obtain ⟨g,u⟩ := onto ⟨y,hy⟩
    exact ⟨g,congrArg Subtype.val u⟩
  have ker : π.ker = center G := by
    ext g
    rw [MonoidHom.mem_ker]
    change (E g : alternatingGroup I).val = 1 ↔ _
    rw [←QuotientGroup.eq_one_iff (N := center G) g]
    exact ⟨fun t => E.injective ((show E g = 1 from Subtype.ext t).trans (map_one E).symm),
      fun t => congrArg Subtype.val ((congrArg E t).trans (map_one E))⟩
  refine ⟨π,⟨?_,ker.le⟩,ker⟩
  exact range.trans (congrArg (@alternatingGroup I _) (Subsingleton.elim _ _))

variable [Finite V] [Nontrivial V] [Finite D]

theorem augmentation (h : Cover σ) (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G) :
    Function.Injective σ ∧
      ∃ π : Deletion.Aug D I →ₗ[D] V, Deletion.Section ρ σ (Deletion.Aug D I) π := by
  obtain ⟨large,r,room,low⟩ := small_dimension h faith d dim order
  obtain ⟨B⟩ := h.block D large
  have s : B.Apart ρ := fun t => B.no_pair h large lin room low t
  obtain ⟨E⟩ := s.edge h large q faith d
  obtain ⟨_,dif⟩ := E.differences h large
  exact ⟨s.injective h large q faith d,dif.section_of_differences lin d h⟩

theorem large_deleted (q : Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (dim : 35 < finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    {l : ℕ} (a : Factors.Alternating (G ⧸ center G) l) :
    center G = ⊥ ∧ PermutationConstituent D ρ := by
  obtain ⟨σ,h,ker⟩ := quotient_cover a
  obtain ⟨inj,π,s⟩ := augmentation h q faith lin d dim order
  exact ⟨ker.symm.trans ((MonoidHom.ker_eq_bot_iff σ).mpr inj),_,inferInstance,σ,_,π,s⟩

end QIso.Supplement.Alternating
