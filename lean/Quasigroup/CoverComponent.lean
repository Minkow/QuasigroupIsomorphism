import Quasigroup.CoverClass

/-! Return to the local perfect group as the ambient group for the
class argument. The kernel maps to the original radical in the pullback. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

abbrev localGroup (i : ι) := above π z (stage π z) i

def localMap (i : ι) : localGroup π z i →* W i :=
  ((Pi.evalMonoidHom W i).comp (up π z)).comp (localGroup π z i).subtype

variable (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem internal (h : Perfect H) : Perfect (⊤ : Subgroup H) := by
  unfold Perfect
  apply Subgroup.map_injective H.subtype_injective
  rw [map_commutator,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  exact h

theorem local_perfect (i : ι) : Perfect (⊤ : Subgroup (localGroup π z i)) :=
  internal (perfect_above π z i)

include sur perf

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem local_sur (i : ι) : Function.Surjective (localMap π z i) := by
  intro a
  obtain ⟨x,m,e⟩ := (components (up_sur π z sur) perf (stage π z)).covers i a
  exact ⟨⟨x,m⟩,e⟩

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem in_axis (i : ι) {x : localGroup π z i} (e : x ∈ (localMap π z i).ker) :
    x.val ∈ radical π z i := by
  refine ⟨x.property,MonoidHom.mem_ker.mpr ?_⟩
  funext j
  by_cases h : i = j
  · subst j; exact e
  exact (components (up_sur π z sur) perf (stage π z)).off i _ x.property j h

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem kernel_image (i : ι) :
    (localMap π z i).ker.map (localGroup π z i).subtype = radical π z i := by
  apply le_antisymm
  · rintro _ ⟨_,m,rfl⟩
    exact in_axis π z sur perf i m
  intro x m
  exact ⟨⟨x,m.1⟩,MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp m.2) i),rfl⟩

end Cover
end QIso.Separation
