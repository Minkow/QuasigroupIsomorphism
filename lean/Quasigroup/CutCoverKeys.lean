import Quasigroup.CutBundleSimple

/-! Taking a quotient by an arbitrary subgroup of the center preserves the simple quotient of a quasisimple group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

theorem center_preimage (s : Function.Surjective f) (p : Perfect (⊤ : Subgroup G))
    (c : f.ker ≤ center G) : (center W).comap f = center G := by
  apply le_antisymm
  · apply central_iff.mp
    apply twice p _ (central_iff.mpr c)
    apply commutator_le.mpr
    intro x _ y hy
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp hy _
  intro x hx
  apply mem_center_iff.mpr
  intro y
  obtain ⟨t,rfl⟩ := s y
  rw [←map_mul,←map_mul,mem_center_iff.mp hx]

theorem descends (s : Function.Surjective f) (q : Quasi G) (c : f.ker ≤ center G) :
    Quasi W := by
  have p : Perfect (⊤ : Subgroup G) := q.perfect
  have k := center_preimage s p c
  have r := p.image f
  rw [map_top_of_surjective _ s] at r
  refine ⟨r,Special.simple_center ?_ ?_⟩
  · intro h
    rw [h,comap_top] at k
    letI := q.simple
    obtain ⟨a,ne⟩ := exists_ne (1 : G ⧸ center G)
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) a
    exact ne ((QuotientGroup.eq_one_iff x).mpr (k ▸ mem_top x))
  intro N n h
  have u : N.comap f ≠ ⊤ := fun eq => h (comap_injective s (eq.trans (comap_top _).symm))
  have v : N.comap f ≤ center G :=
    Component.central (Or.inr q) inferInstance u
  rw [←k] at v
  intro y hy
  obtain ⟨x,rfl⟩ := s y
  exact v (show x ∈ N.comap f from hy)

end QIso.Cut

