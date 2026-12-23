import Quasigroup.Skew
import Quasigroup.ZeroStabilizer

/-! Convert an affine answer to the next isometry group.
Correct each conjugated generator once. No enumeration of products
of these generators is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

variable {q : L.space} {v : L.approx} (ok : (L.centered q).error v = -q)
    (S : Set L.approx) (gen : Subgroup.closure S = (L.centered q).homogeneous)

include ok gen in
theorem generators_mod :
    Subgroup.closure (L.reduce '' (L.conjugateBy v '' S)) = (exactGroup R).map L.reduce := by
  rw [← MonoidHom.map_closure,← MonoidHom.map_closure,gen,L.recover ok]

def corrects (f : ↥S → Rˣ) (v : L.approx) :=
  ∀ s, norm (f s) = 1 ∧ ∃ y, ∃ hy : y ∈ L.J, L.bump y hy * L.conjugateBy v s.val = f s

include ok gen in
theorem correct_each : ∃ f, L.corrects S f v := by
  have ex : ∀ s : ↥S, ∃ x, norm x = 1 ∧
      ∃ y, ∃ hy : y ∈ L.J, L.bump y hy * L.conjugateBy v s.val = x := by
    intro s
    have h : L.reduce (L.conjugateBy v s.val) ∈ (exactGroup R).map L.reduce := by
      rw [← L.generators_mod ok S gen]
      exact Subgroup.subset_closure (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ s.property))
    obtain ⟨x,hx,e⟩ := h
    exact ⟨x,hx,(L.fiber _ _).mp e⟩
  choose f hf using ex
  exact ⟨f,hf⟩

theorem unchanged {f : ↥S → Rˣ} (h : L.corrects S f v) :
    L.reduce '' Set.range f = L.reduce '' (L.conjugateBy v '' S) := by
  have valid (s : ↥S) : L.reduce (f s) = L.reduce (L.conjugateBy v s.val) :=
    (L.fiber _ _).mpr (h s).2
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨_,Set.mem_image_of_mem _ s.property,(valid s).symm⟩
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  exact ⟨_,Set.mem_range_self ⟨s,hs⟩,valid ⟨s,hs⟩⟩

variable {p : ℕ} [Module (ZMod p) R]

include ok gen in
theorem strengthened (X : Set R) (spans : Submodule.span (ZMod p) X =
    L.skew.toZModSubmodule p) {f : ↥S → Rˣ} (h : L.corrects S f v) :
    Subgroup.closure (Set.range f ∪ L.principal X) = exactGroup R := by
  apply Gluing.generate_lifts L.reduce
  · rintro _ ⟨s,rfl⟩
    exact (h s).1
  · rw [L.unchanged S h,L.generators_mod ok S gen]
  exact L.kernel_basis X spans

end QIso.Congruence.Layer
