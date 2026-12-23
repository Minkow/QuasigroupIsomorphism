import Quasigroup.SparseRows

/-! Count all frequent intercepts before deleting hits. The exceptional point list is bounded independently of any choice of representatives in the relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B] [Fintype B]
  (R : A → Finset B)
variable (M : Finset (A →+ B)) (τ : ℝ)

def frequent (L : A →+ B) :=
  common (pairs R) (shift L) (τ*Fintype.card A)

def values := M.biUnion (frequent R τ)
def clean := ∀ b ∈ values R M τ, b = 0
def keep := M.filter (fun L => 0 ∈ frequent R τ L)

def residual (x : A) := (R x).filter fun y =>
  ∀ L ∈ M, y-L x ∉ frequent R τ L

theorem popular_iff (L : A →+ B) (b : B) :
    b ∈ frequent R τ L ↔ τ*Fintype.card A ≤ freq (pairs R) (shift L) b :=
  is_common _ _ _ _

theorem inc (x : A) : residual R M τ x ⊆ R x := filter_subset _ _

theorem all_hits {x : A} {y : B} (v : clean R M τ) (t : y ∈ R x)
    (w : y ∉ residual R M τ x) : ∃ L ∈ keep R M τ, L x = y := by
  rw [residual,mem_filter,not_and] at w
  specialize w t
  push_neg at w
  obtain ⟨L,e,h⟩ := w
  have d : y-L x = 0 := v _ (mem_biUnion.mpr ⟨L,e,h⟩)
  rw [d] at h
  exact ⟨L,mem_filter.mpr ⟨e,h⟩,(sub_eq_zero.mp d).symm⟩

theorem only_hits {x : A} {y : B} (h : y ∈ residual R M τ x) {L : A →+ B}
    (u : L ∈ keep R M τ) : L x ≠ y := by
  obtain ⟨i,e⟩ := mem_filter.mp u
  intro w
  apply (mem_filter.mp h).2 L i
  rwa [w,sub_self]

theorem single {D : ℝ} (p : 0 < τ) (j : thin R D) (L : A →+ B) :
    num (frequent R τ L) ≤ D/τ := by
  have h := (common_bound (pairs R) (shift L) (τ*Fintype.card A)).trans (small R j)
  rw [← mul_assoc,mul_comm (Fintype.card A : ℝ)] at h
  exact (le_div_iff₀ p).mpr (le_of_mul_le_mul_right h (Nat.cast_pos.mpr Fintype.card_pos))

theorem budget {D : ℝ} (p : 0 < τ) (j : thin R D) :
    num (values R M τ) ≤ num M * (D/τ) := by
  have b : num (values R M τ) ≤ ∑ L ∈ M, num (frequent R τ L) := by
    rw [num,values]
    simp only [num,← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  exact b.trans (few fun L _ => single R τ p j L)

end QIso.Sparse

