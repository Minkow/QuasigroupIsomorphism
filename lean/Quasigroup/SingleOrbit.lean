import Quasigroup.OriginSection
import Mathlib.Data.Finite.Sigma

/-! Take all vectors in individual row quotients as positions.
Tagging a zero vector by its row is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Module Finset
universe u v w r s
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {G : Type w} [Group G] {X : Type r} {J : Type s}

namespace Single
variable [DecidableEq J]
    {D : J → Type v} [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]

def one (D : J → Type v) [∀ j, AddCommGroup (D j)] (x : Σ j, D j) : Space D :=
  Pi.single x.fst x.snd

abbrev Atoms (D : J → Type v) [∀ j, AddCommGroup (D j)] := ↥(Set.range (one D))

theorem single (j : J) (x : D j) : Pi.single j x ∈ Set.range (one D) := ⟨⟨j,x⟩,rfl⟩

instance [Finite J] [∀ j, Finite (D j)] : Finite (Atoms D) :=
  Set.finite_range (one D)

theorem count [Fintype J] [∀ j, Finite (D j)] :
    Nat.card (Atoms D) ≤ ∑ j, Nat.card (D j) := by
  rw [← Nat.card_sigma]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization (one D)) Set.rangeFactorization_surjective

theorem span [Fintype J] (k : Type u) [Field k] [∀ j, Module k (D j)] :
    Submodule.span k (Set.range (fun x : Atoms D => x.val)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← sum_singles x]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨⟨_,single j (x j)⟩,rfl⟩

variable (ρ : G →* End k (Space D)) (e : G → Equiv.Perm J)
    (block : ∀ g, BlockMap (ρ g) (e g))

include block in
theorem stay (g : G) {x : Space D} (hx : x ∈ Set.range (one D)) : ρ g x ∈ Set.range (one D) := by
  obtain ⟨⟨j,y⟩,rfl⟩ := hx
  let i := (e g).symm j
  let z := ρ g (Pi.single j y)
  refine ⟨⟨i,z i⟩,?_⟩
  funext r
  change Pi.single i (z i) r = z r
  by_cases eq : r = i
  · subst r; rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne eq]
  exact (block g _ r (Pi.single_eq_of_ne (fun a => eq ((e g).eq_symm_apply.mpr a)) y)).symm

def action : G →* Equiv.Perm (Atoms D) where
  toFun g := {
    toFun := fun x => ⟨_,stay ρ e block g x.property⟩
    invFun := fun x => ⟨_,stay ρ e block g⁻¹ x.property⟩
    left_inv := fun x => Subtype.ext (by
      change (ρ g⁻¹ * ρ g) x.val = x.val
      rw [← map_mul,inv_mul_cancel,map_one]; rfl)
    right_inv := fun x => Subtype.ext (by
      change (ρ g * ρ g⁻¹) x.val = x.val
      rw [← map_mul,mul_inv_cancel,map_one]; rfl) }
  map_one' := Equiv.ext fun x => Subtype.ext (by
    change ρ 1 x.val = x.val
    rw [map_one]; rfl)
  map_mul' g h := Equiv.ext fun x => Subtype.ext (DFunLike.congr_fun (map_mul ρ g h) x.val)

def origin [Fintype J] [∀ j, Finite (D j)] : Origin (action ρ e block) ρ := by
  letI := Fintype.ofFinite (Atoms D)
  exact presentation (fun x : Atoms D => x.val) _ _ (span k) (fun _ _ => rfl)

end Single
end QIso.Gluing
