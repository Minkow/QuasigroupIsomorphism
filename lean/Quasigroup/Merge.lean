import Quasigroup.Basic
import Mathlib.Algebra.Group.Action.Basic

/-!
# Cosets and branch merging (§3)

All compositions here are right to left. The index type consists of the
successful branches. It can be arbitrary, finite or infinite.
-/
set_option autoImplicit false
namespace QIso

universe u v
variable {G : Type u} [Group G]

def coset (g : G) (H : Subgroup G) : Set G := {x | g⁻¹ * x ∈ H}

theorem mem_coset {g x : G} {H : Subgroup G} :
    x ∈ coset g H ↔ ∃ h ∈ H, g * h = x := by
  change g⁻¹ * x ∈ H ↔ _
  constructor
  · intro hx
    exact ⟨_, hx, mul_inv_cancel_left g x⟩
  · rintro ⟨h, hh, rfl⟩
    simpa using hh

/-- Semantic specification of a transporter. -/
def Transports {X : Type v} [MulAction G X] (x y : X) (g : G) : Prop := g • x = y

def stabilizes {X : Type v} [MulAction G X] (x : X) : Subgroup G where
  carrier := {g | g • x = x}
  one_mem' := one_smul _ _
  mul_mem' := by
    intro g h hg hh
    change g • x = x at hg
    change h • x = x at hh
    change (g * h) • x = x
    rw [mul_smul, hh, hg]
  inv_mem' := by
    intro g hg
    change g • x = x at hg
    change g⁻¹ • x = x
    exact (congrArg (fun y => g⁻¹ • y) hg).symm.trans (inv_smul_smul g x)

theorem transporter_coset {X : Type v} [MulAction G X] {x y : X} {g : G}
    (hg : Transports x y g) (k : G) :
    Transports x y k ↔ k ∈ coset g (stabilizes (G := G) x) := by
  change k • x = y ↔ (g⁻¹ * k) • x = x
  change g • x = y at hg
  rw [← hg, mul_smul]
  constructor
  · intro h
    rw [h, inv_smul_smul]
  · intro h
    simpa only [smul_inv_smul] using congrArg (fun y => g • y) h

variable {ι : Type v}

/-- Keep each subgroup and one representative difference per branch. -/
def mergedGroup (u : G) (r : ι → G) (H : ι → Subgroup G) : Subgroup G :=
  Subgroup.closure {g | (∃ i, g ∈ H i) ∨ ∃ i, g = u⁻¹ * r i}

/-- Lemma 3.1. Exact coverage is required only after projection. -/
theorem merge_cosets (u : G) (r : ι → G) (H : ι → Subgroup G) (K : Subgroup G)
    (cover : ∀ x, x ∈ coset u K ↔ ∃ i, x ∈ coset (r i) (H i)) :
    mergedGroup u r H = K := by
  have diff (i : ι) : u⁻¹ * r i ∈ K := by
    change r i ∈ coset u K
    exact (cover _).mpr ⟨i, mem_coset.mpr ⟨1, (H i).one_mem, mul_one _⟩⟩
  apply le_antisymm
  · refine (Subgroup.closure_le K).mpr ?_
    rintro g (⟨i, h⟩ | ⟨i, rfl⟩)
    · have hrg : u⁻¹ * (r i * g) ∈ K :=
        (cover _).mpr ⟨i, mem_coset.mpr ⟨g, h, rfl⟩⟩
      rw [← mul_assoc] at hrg
      simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem (diff i)) hrg
    · exact diff i
  · intro k hk
    obtain ⟨i, hi⟩ := (cover (u * k)).mp (mem_coset.mpr ⟨k, hk, rfl⟩)
    obtain ⟨g, hg, he⟩ := mem_coset.mp hi
    have h1 : u⁻¹ * r i ∈ mergedGroup u r H :=
      Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
    have h2 : g ∈ mergedGroup u r H :=
      Subgroup.subset_closure (Or.inl ⟨i, hg⟩)
    have hm := (mergedGroup u r H).mul_mem h1 h2
    rwa [mul_assoc, he, inv_mul_cancel_left] at hm

end QIso
