import Quasigroup.SparseAlternative

/-! A simultaneous exceptional set for a family of projected relations. The bound charges indices even when their exceptional sets overlap. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [Fintype A] {B : Type v} [Fintype B] {C : Type w} [Fintype C]
  {J : Type t} [Fintype J]
variable {Y : J → Type w} [∀ i, Fintype (Y i)]
  (R : A → Finset B) (π : ∀ i, B → Y i)

def projected (i : J) (x : A) := (R x).image (π i)
def any (E : J → A → Prop) (x : A) := ∃ i, E i x

omit [Fintype A] [Fintype B] [Fintype J] [∀ i, Fintype (Y i)] in
theorem projects {L : ℝ} (j : thin R L) (i : J) : thin (projected R π i) L :=
  fun x => (num_image (π i) (R x)).trans (j x)

theorem union (E : J → A → Prop) : density (any E) ≤ ∑ i, density (E i) :=
  (mean_le fun x => some_tag (p := any E x) (q := fun i => E i x) (fun h => h)).trans_eq
    (mean_sum fun x i => tag (E i x))

theorem price (E : J → A → Prop) {γ : ℝ} (g : ∀ i, density (E i) ≤ γ) :
    density (any E) ≤ Fintype.card J * γ := by
  apply (union E).trans
  simpa only [num,card_univ] using
    (few (S := univ) (g := fun i => density (E i)) (fun i _ => g i))

end QIso.Sparse

