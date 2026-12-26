import Supplement.Index.Annihilator

/-!
# Counting characters supported by a permutation action

Only characters trivial on some point stabilizer count. Conjugation
shows that one test per orbit suffices. The sum of stabilizer indices
then pays for every such character, without a splitting field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]

abbrev Support (G : Type u) [Group G] (X : Type w) [MulAction G X]
    (Z : Type v) [CommGroup Z] :=
  {χ : G →* Z // ∃ x : X, stabilizer G x ≤ χ.ker}

theorem supported_at {x y : X} (χ : G →* Z) (s : stabilizer G x ≤ χ.ker)
    (m : y ∈ orbit G x) : stabilizer G y ≤ χ.ker := by
  obtain ⟨g,rfl⟩ := m
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  rintro _ ⟨b,p,rfl⟩
  exact (inferInstance : χ.ker.Normal).conj_mem _ (s p) g

variable [Finite G] [Finite X] [Finite Z]
attribute [local instance] finiteHom

theorem support_bound (G : Type u) [Group G] [Finite G] (X : Type w) [MulAction G X]
    [Finite X] (c : PrimeLine Z) : Nat.card (Support G X Z) ≤ Nat.card X := by
  let F (w : orbitRel.Quotient G X) := Characters Z (stabilizer G w.out)
  let t : (Σ w, F w) → Support G X Z := fun a => ⟨a.2.val,a.1.out,a.2.property⟩
  have onto : Function.Surjective t := by
    rintro ⟨χ,x,h⟩
    let y : orbitRel.Quotient G X := Quotient.mk _ x
    have m : y.out ∈ orbit G x := orbitRel_apply.mp (Quotient.exact (Quotient.out_eq y))
    exact ⟨⟨y,χ,supported_at χ h m⟩,rfl⟩
  letI := Fintype.ofFinite (orbitRel.Quotient G X)
  apply (Nat.card_le_card_of_surjective t onto).trans
  rw [Nat.card_congr (selfEquivSigmaOrbits G X),Nat.card_sigma,Nat.card_sigma]
  apply Finset.sum_le_sum
  intro w _
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G w.out),←Subgroup.index_eq_card]
  exact character_count c _

end QIso.Supplement.Index
