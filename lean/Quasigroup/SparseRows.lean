import Quasigroup.EnergyAffineGrid

/-! Treat a multivalued relation as a finite set of pairs and extract a partial graph only for the counting argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [Fintype A] {B : Type v} [Fintype B] {C : Type w} [Fintype C]
  (R : A → Finset B)

def pairs := (univ ×ˢ univ).filter (fun z : A × B => z.2 ∈ R z.1)
def occupied (x : A) := (R x).Nonempty
def thin (L : ℝ) := ∀ x, num (R x) ≤ L

omit [Fintype A] [Fintype B] in
theorem thinner {T : A → Finset B} {L : ℝ} (h : thin R L) (j : ∀ x, T x ⊆ R x) :
    thin T L := fun x => (num_mono (j x)).trans (h x)

theorem mem (x : A) (y : B) : (x,y) ∈ pairs R ↔ y ∈ R x := by simp [pairs]

theorem included {T : A → Finset B} (j : ∀ x, T x ⊆ R x) : pairs T ⊆ pairs R :=
  fun ⟨x,y⟩ g => (mem R x y).mpr (j x ((mem T x y).mp g))

theorem exact_size : num (pairs R) = ∑ x, num (R x) := by
  rw [pairs,layer _ _ (fun x y => y ∈ R x)]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  ext; simp

theorem small {L : ℝ} (r : thin R L) : num (pairs R) ≤ Fintype.card A * L := by
  rw [exact_size]
  simpa only [num,card_univ] using (few (g := fun x => num (R x))
    (S := univ) (fun x _ => r x))

omit [Fintype A] [Fintype B] in
theorem pick [Nonempty B] : ∃ f : A → B, ∀ x, occupied R x → f x ∈ R x := by
  choose f h using (show ∀ x, ∃ b, occupied R x → b ∈ R x from by
    intro x
    by_cases a : occupied R x
    · obtain ⟨b,v⟩ := a
      exact ⟨b, fun _ => v⟩
    exact ⟨Classical.arbitrary B,fun w => (a w).elim⟩)
  exact ⟨f,h⟩

variable {P : A → Prop} {f : A → B}
theorem table_subset (v : ∀ x, P x → f x ∈ R x) : graph f P ⊆ pairs R := by
  intro z a
  obtain ⟨x,t,rfl⟩ := mem_image.mp a
  exact (mem R _ _).mpr (v x (mem_filter.mp t).2)

end QIso.Sparse

