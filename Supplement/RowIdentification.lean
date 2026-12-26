import Supplement.ProjectiveLaw
import Supplement.HermitianCoordinates
import Supplement.QuadraticMatched

/-!
# Reduction to the numerical identification of classical simple groups

The numerical statement compares family labels, matrix field orders
and dimensions. Its proof is in Recognition.Conclusion. Here we turn
that equality into a choice of common coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Tensor.Problem.NaturalAction
universe u v w

def RowIdentification (p : ℕ) : Prop :=
  ∀ (K V : Type v) [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] (J : Subgroup (V ≃ₗ[K] V)) (f : Family),
  ∀ (L W : Type w) [Field L] [Finite L] [CharP L p] [AddCommGroup W] [Finite W]
    [Module L W] (D : Subgroup (W ≃ₗ[L] W)) (g : Family),
    35 < finrank K V → 35 < finrank L W → Row K V J f → Row L W D g →
    SimpleImage J → SimpleImage D → Nonempty (Projectivization J ≃* Projectivization D) →
    f = g ∧ Nat.card K = Nat.card L ∧ finrank K V = finrank L W

theorem odd_nonsplit {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {q : V → K} (odd : ¬ Even (finrank K V)) : ¬ Split K q := by
  rintro ⟨U,e,_⟩
  exact odd ⟨finrank K U,by omega⟩

theorem matching_rows (p : ℕ) [Fact p.Prime]
    {K V : Type v} [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] {J : Subgroup (V ≃ₗ[K] V)} {f : Family}
    {L W : Type w} [Field L] [Finite L] [AddCommGroup W] [Finite W]
    [Module L W] {D : Subgroup (W ≃ₗ[L] W)}
    (r : Row K V J f) (s : Row L W D f) (hi : 0 < finrank K V)
    (fields : Nat.card K = Nat.card L) (eq : finrank K V = finrank L W) :
    inCommon J D := by
  obtain ⟨τ⟩ := equal_fields fields
  cases r with
  | linear =>
    cases s
    exact Coordinates.linear fields eq
  | unitary B bn bi bh =>
    cases s with
    | unitary E en ei eh =>
      obtain ⟨F,hF⟩ := Hermitian.coordinates p B E bn en bi ei bh eh τ eq
      exact F.forms one_ne_zero (fun x y => by rw [one_mul,hF])
  | symplectic B bi ba _ =>
    cases s with
    | symplectic E ei ea _ =>
      obtain ⟨F,hF⟩ := Alternating.coordinates B E bi ei ba ea τ eq
      exact F.forms one_ne_zero (fun x y => by rw [one_mul,hF])
  | odd _ _ b odd _ =>
    cases s with
    | odd _ _ e odd' _ =>
      exact Quadratic.common τ b e eq hi (iff_of_false (odd_nonsplit odd) (odd_nonsplit odd'))
  | plus _ _ b _ h =>
    cases s with
    | plus _ _ e _ t => exact Quadratic.common τ b e eq hi (iff_of_true h t)
  | minus _ _ b _ h =>
    cases s with
    | minus _ _ e _ t => exact Quadratic.common τ b e eq hi (iff_of_false h t)

theorem identification_of_rows (p : ℕ) [Fact p.Prime] (identify : RowIdentification.{v,w} p) :
    Identification.{v,w} p := by
  intro K V _ _ _ _ _ _ J L W _ _ _ _ _ _ D d e r s sj sd h
  obtain ⟨f,u⟩ := r.row
  obtain ⟨g,t⟩ := s.row
  obtain ⟨rfl,fields,eq⟩ := identify K V J f L W D g d e u t sj sd h
  exact matching_rows p u t (by omega) fields eq

theorem projective_of_rows (p : ℕ) [Fact p.Prime]
    (identify : RowIdentification.{v,v} p) (aut : Automorphisms.{v} p) :
    ProjectiveLaw.{u,v,w} p :=
  projective_of_matrix_groups p (identification_of_rows p identify) aut

end QIso.Supplement
