import Quasigroup.RootBatches

/-! All forcing rows occur in the originally prescribed list family.
The additional roots and the rows for different triple tests may
depend on which batches are good. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

namespace Family
variable [Fintype α] (V : Family P) {a h : ℕ}

abbrev Strip (a : ℕ) :=
  {J : Finset V.Names // J ⊆ V.active ∧ J.card ≤ a}

def missed (G Z : Finset V.Names) := V.active \ (G ∪ Z)

structure Plan (a : ℕ) (G Z : Finset V.Names) where
  row : V.Names → V.Strip a
  contains : ∀ i ∈ V.missed G Z, i ∈ (row i).val
  other : ∀ i ∈ V.missed G Z, ∀ j ∈ (row i).val, j ≠ i → j ∈ G ∪ Z
  fixes : ∀ i ∈ V.missed G Z, V.implies ((row i).val.erase i) i

theorem away (G Z : Finset V.Names) (x : V.Names) (out : x ∉ insert V.zero G ∪ Z) :
    x ∈ V.missed G Z := by
  simp only [missed,active,mem_sdiff,mem_erase,mem_univ,and_true,mem_union,mem_insert] at *
  tauto

theorem plan [DecidableEq α] {G : Finset V.Names} (valid : G ⊆ V.active)
    (cover : 2^h*(V.points G).card ≥ Fintype.card α) (room : h+3 ≤ a) :
    ∃ Z ⊆ V.active, Z.card ≤ h ∧ Nonempty (V.Plan a G Z) := by
  obtain ⟨Z,sub,few,reach⟩ := V.short G cover
  choose A old one two using reach
  have j (i : V.Names) (hi : i ∈ V.missed G Z) :
      insert i (Z ∪ A i) ⊆ V.active ∧ (insert i (Z ∪ A i)).card ≤ a := by
    refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1,union_subset sub ((old i).trans valid)⟩,?_⟩
    have e := card_union_le Z (A i)
    exact (card_insert_le _ _).trans (by have := one i; omega)
  let f (i : V.Names) : V.Strip a :=
    if hi : i ∈ V.missed G Z then ⟨_,j i hi⟩ else ⟨∅,empty_subset _,by simp⟩
  have e (i : V.Names) (hi : i ∈ V.missed G Z) : (f i).val = insert i (Z ∪ A i) := by
    simp only [f,dif_pos hi]
  refine ⟨Z,sub,few,⟨⟨f,fun i hi => by rw [e i hi]; exact mem_insert_self _ _,?_,?_⟩⟩⟩
  · intro i hi x hx ne
    rw [e i hi] at hx
    rcases mem_union.mp ((mem_insert.mp hx).resolve_left ne) with z|b
    · exact mem_union_right _ z
    exact mem_union_left _ (old i b)
  intro i hi
  have out : i ∉ Z ∪ A i := fun q => (mem_sdiff.mp hi).2 (by
    rcases mem_union.mp q with z|b
    · exact mem_union_right _ z
    exact mem_union_left _ (old i b))
  rw [e i hi,erase_insert out]
  exact two i

end Family
end QIso.Glue
