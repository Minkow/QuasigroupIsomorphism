import Quasigroup.InnerLayerTest
import Quasigroup.CoverComponent

/-! Restrict to the perfect subgroup on a single axis. Its kernel is the actual intersection with the global kernel. The bound uses only the order of the latter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000

variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {P : ι → Subgroup G} {f : G →* ∀ i, C i}
    {c : ι → ℕ} {t k : ℕ} {A : Finset ℕ}


def read (f : G →* ∀ i, C i) (P : ι → Subgroup G) (i : ι) : P i →* C i :=
  ((Pi.evalMonoidHom C i).comp f).comp (P i).subtype

variable (d : Slices f P)
include d

theorem onto (i : ι) : Function.Surjective (read f P i) := by
  intro y
  obtain ⟨x,m,e⟩ := d.covers i y
  exact ⟨⟨x,m⟩,e⟩

theorem vanishing (i : ι) {x : P i} (e : x ∈ (read f P i).ker) : x.val ∈ f.ker := by
  apply MonoidHom.mem_ker.mpr
  funext j
  by_cases h : i = j
  · subst j; exact e
  exact d.off _ _ x.property _ h

theorem kernel (i : ι) : (read f P i).ker.map (P i).subtype = P i ⊓ f.ker := by
  apply le_antisymm
  · rintro x ⟨y,m,rfl⟩
    exact ⟨y.property,vanishing d i m⟩
  intro x m
  refine ⟨⟨x,m.1⟩,?_,rfl⟩
  exact MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp m.2) i)

theorem return_part (i : ι) :
    (part (read f P i)).map (P i).subtype = ⁅P i,P i ⊓ f.ker⁆ := by
  rw [part,map_commutator,←MonoidHom.range_eq_map,range_subtype,kernel d]

def embedding (d : Slices f P) (i : ι) : (read f P i).ker →* f.ker :=
  ((P i).subtype.comp (read f P i).ker.subtype).codRestrict f.ker
    (fun x => vanishing d i x.property)

theorem inject (i : ι) : Function.Injective (embedding d i) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) h))

theorem estimate [Finite G] [Fact p.Prime] [IsSolvable f.ker]
    (i : ι) (test : Tests (C i) p a b) (pf : Perfect (P i)) (mass : Nat.card f.ker ≤ 2^a) :
    IsPGroup p ↥(⁅P i,P i ⊓ f.ker⁆ : Subgroup G) ∧ ClassLE ⁅P i,P i ⊓ f.ker⁆ (Corners.classCap b) := by
  haveI := solvable_of_solvable_injective (inject d i)
  have size := (Nat.card_le_card_of_injective _ (inject d i)).trans mass
  obtain ⟨pg,h⟩ := local_bound test (Cover.internal pf) _ (onto d i) size
  rw [←return_part d]
  exact ⟨pg.map _,Cover.mapped _ h⟩

end QIso.Separation.InnerLayer

