import Supplement.Realization.InverseTranspose
import Supplement.Recognition.Present

/-!
# The linear row

The inverse image of a point stabilizer has minimum local index.
It stabilizes either a line or a covector line. In the second case
the inverse-transpose factor is separated before taking the closure.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev LinearQuotient (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  Special K V ⧸ Subgroup.center (Special K V)

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p]
  (hi : 2 < finrank K V) (β : LinearAut K V)
include p hi

theorem linear_implement [Finite W] (hj : 2 < finrank K W) (d : finrank K W = finrank K V)
    (C : Cover (Special K W) (LinearQuotient K V)) (E : Cover (Special K V) (LinearQuotient K V))
    {e : OrdinaryPoint K W ≃ OrdinaryPoint K V} (m : Matches (ordinaryAction C) (ordinaryAction E) e)
    (ρ : Special K V →* (W ≃ₗ[K] W)) (j : Special K V → Special K W)
    (r : ∀ a, (j a).val = ρ a)
    (k : ∀ a b, β (QuotientGroup.mk a) = QuotientGroup.mk b → C.π (j a) = E.π b) :
    ∃ D, Induces ρ D β := by
  let f : JoinMap (ordinary K W hj) (ordinary K V hi) :=
    ⟨e,ordinary_joins hj p hi m⟩
  obtain ⟨D,h⟩ := ordinary_coordinates hj hi f d
  refine ⟨D,h.induces (ordinary_spans K W hj) ρ β ?_⟩
  intro a b eq x y l
  rw [←r]
  exact l.transport (h := ordinary_admits K W) (k := ordinary_admits K V) m (j a) b (k a b eq)

theorem linear_case : β ∈ Subgroup.closure (linearGenerators K V) := by
  letI := Implementer.finiteLinear K V
  let C := centralCover (linear_separated hi) β
  let E := centralCover (linear_separated hi) (MulEquiv.refl _)
  obtain ⟨Y⟩ := ordinary_nonempty hi
  let A := stab (ordinaryAction E) Y
  have h := (ordinary_transitive p E (Or.inl hi)).index Y
  rcases ordinary_minimal C p hi (ordinary_local p hi E Y) h.le with ⟨X,t⟩|⟨X,t⟩
  · obtain ⟨e,m⟩ := match_of_stab (ordinary_transitive p C (Or.inl hi)) (ordinary_transitive p E (Or.inl hi))
      X Y t.symm
    obtain ⟨D,r⟩ := linear_implement p hi β hi rfl C E m (Special K V).subtype id
      (fun _ => rfl) (fun _ _ eq => eq)
    exact Subgroup.subset_closure (Or.inl ⟨D,r⟩)
  letI := dual_finite K V
  have b : 2 < finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact hi
  obtain ⟨e,m⟩ := match_of_stab (ordinary_transitive p (dualCover C) (Or.inl b))
    (ordinary_transitive p E (Or.inl hi)) X Y t.symm
  obtain ⟨D,r⟩ := linear_implement p hi β b Subspace.dual_finrank_eq (dualCover C) E m
    (contragredient (Special K V).subtype) (contraSpecial K V)
    (fun _ => rfl) (fun a _ eq => (dual_π C a).trans eq)
  exact dual_generated hi β D r

end QIso.Supplement.Realization
