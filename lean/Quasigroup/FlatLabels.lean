import Quasigroup.Pivot
import Quasigroup.Incidence

/-! Count distinct coordinate readings after contraction. Different
points need not have different readings at a fixed coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u v w
variable {X : Type u} [DecidableEq X] {R : Rank X} {B S Z : Finset X} {x y : X} {k : ℕ}

theorem label_count {I : Type v} {A : Type w} [DecidableEq A] (U : Finset I)
    (f : I → X → A)
    (sep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∃ i ∈ U, f i a ≠ f i b)
    (cap : ∀ i ∈ U, (Z.image (f i)).card ≤ k) : Z.card ≤ k^U.card := by
  let C (i : ↥U) := ↥(Z.image (f i))
  let L (a : ↥Z) (i : ↥U) : C i := ⟨f i a,mem_image_of_mem _ a.property⟩
  have inj : Function.Injective L := by
    intro a b e
    apply Subtype.ext
    by_contra bad
    obtain ⟨i,hi,diff⟩ := sep a a.property b b.property bad
    exact diff (congrArg Subtype.val (congrFun e ⟨i,hi⟩))
  have t := Fintype.card_le_of_injective L inj
  rw [Fintype.card_coe,Fintype.card_pi] at t
  refine t.trans ?_
  calc
    _ ≤ ∏ _ : ↥U, k := by
      apply prod_le_prod'
      intro i _
      unfold C
      rw [Fintype.card_coe]
      exact cap i.val i.property
    _ = _ := by rw [prod_const,card_univ,Fintype.card_coe]

def SmallLines (R : Rank X) (B : Finset X) (k : ℕ) : Prop :=
  ∀ S ⊂ B, ∀ x ∈ B, ∀ y ∈ B, R.Apart S x y → ∀ Z : Finset X,
    (∀ z ∈ Z, R.Interior S x y z) → Set.InjOn (R.direction S) ↑Z → Z.card ≤ k

theorem SmallLines.restrict (lines : R.SmallLines B k) (sub : S ⊆ B) : R.SmallLines S k :=
  fun _ h _ hx _ hy => lines _ (Finset.ssubset_of_ssubset_of_subset h sub) _ (sub hx) _ (sub hy)

theorem SmallLines.image (lines : R.SmallLines B k) (proper : S ⊂ B)
    (hx : x ∈ B) (hy : y ∈ B) (pair : R.Apart S x y)
    (inner : ∀ z ∈ Z, R.Interior S x y z) : (Z.image (R.direction S)).card ≤ k := by
  have onto : Set.SurjOn (R.direction S) (↑Z) ↑(Z.image (R.direction S)) :=
    by rw [coe_image]; exact Set.Subset.rfl
  obtain ⟨U,sub,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  rw [← eq,card_image_iff.mpr inj]
  exact lines S proper _ hx _ hy pair U (fun z hz => inner z (sub hz)) inj

theorem SmallLines.read (lines : R.SmallLines B k) (base : R.r B = B.card)
    (hx : x ∈ B) (hy : y ∈ B.erase x) (span : R.Spans B Z)
    (pivot : ∀ z ∈ Z, ¬R.Has (B.erase x) z) :
    (Z.image (R.direction ((B.erase x).erase y))).card ≤ k+1 := by
  let T := (B.erase x).erase y
  let V := Z.filter fun z => ¬R.Has (insert x T) z
  have cond (z : X) (hz : z ∈ V) : R.Interior T x y z := by
    obtain ⟨h,f⟩ := mem_filter.mp hz
    refine ⟨?_,f,?_⟩
    · unfold T
      rw [insert_erase hy,insert_erase hx]
      exact span z h
    · unfold T
      rw [insert_erase hy]
      exact pivot z h
  have line := lines.image (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hy) (erase_subset x B))
    hx (mem_erase.mp hy).2 (expose_pair base hx hy) cond
  have sub : Z.image (R.direction T) ⊆ insert (R.direction T x) (V.image (R.direction T)) := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    by_cases e : R.Has (insert x T) z
    · have nz : ¬R.Has T z := fun f => pivot z hz (f.up (erase_subset _ _))
      exact mem_insert.mpr (Or.inl (direction_iff.mpr (parallel_of_dep e nz).toLink))
    exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hz,e⟩)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right line 1))

end QIso.Geometry.Rank
