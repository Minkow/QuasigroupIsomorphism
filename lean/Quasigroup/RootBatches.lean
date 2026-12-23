import Quasigroup.BatchForcing

/-! Two root sets in the same partition. Only the second one is
used to specify a single test. Batches need not have equal sizes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

namespace Family
variable [Fintype α] [DecidableEq α] (V : Family P)

def names (R : Finset α) := (R.image V.label).erase V.zero

omit [Fintype α] [DecidableEq α] in
theorem names_size (R : Finset α) : (V.names R).card ≤ R.card := card_erase_le.trans card_image_le

omit [DecidableEq α] in
theorem valid (R : Finset α) : V.names R ⊆ V.active := fun _ h =>
  mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩

omit [Fintype α] [DecidableEq α] in
theorem includes (R : Finset α) : (↑R : Set α) ⊆ V.row (V.names R) := by
  intro x hx
  by_cases h : x ∈ V.H.S
  · exact Or.inl h
  exact Or.inr (mem_erase.mpr ⟨mt (V.at_zero _).mp h,mem_image_of_mem _ hx⟩)

theorem roots : ∃ Z ⊆ V.active,
    2^Z.card*V.H.S.card ≤ Fintype.card α ∧ ∀ i, V.implies Z i := by
  obtain ⟨R,eq,le⟩ := P.root_count V.H.S
  refine ⟨V.names R,V.valid R,(Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (V.names_size R))).trans le,?_⟩
  intro _ x _
  have hx : x ∈ P.generated (V.H.S ∪ R) := by rw [eq]; exact mem_univ _
  exact P.gen_mono (by rw [coe_union]; exact Set.union_subset (V.old _) (V.includes R))
    ((P.in_generated _ _).mp hx)

def points (G : Finset V.Names) := univ.filter fun x => x ∈ V.row G

omit [DecidableEq α] in
theorem in_points (G : Finset V.Names) {x : α} : x ∈ V.points G ↔ x ∈ V.row G :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype α] in
theorem inputs (G : Finset V.Names) {x y : α} (h : x ∈ V.row G) (k : y ∈ V.row G) :
    V.names {x,y} ⊆ G := by
  intro i hi
  obtain ⟨ne,e⟩ := mem_erase.mp hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  have f : u ∈ V.row G := by
    rcases mem_insert.mp hu with a|a
    · exact a.symm ▸ h
    exact (mem_singleton.mp a).symm ▸ k
  exact f.resolve_left (mt (V.at_zero _).mpr ne)

theorem short (G : Finset V.Names) {h : ℕ} (cover : 2^h*(V.points G).card ≥ Fintype.card α) :
    ∃ Z ⊆ V.active, Z.card ≤ h ∧
      ∀ i, ∃ A ⊆ G, A.card ≤ 2 ∧ V.implies (Z ∪ A) i := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  obtain ⟨R,small,reach⟩ := P.two_good (V.points G) h cover
  refine ⟨V.names R,V.valid R,(V.names_size _).trans small,?_⟩
  intro i
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨y,hy,z,hz,path⟩ := reach x
  have p := V.inputs G ((V.in_points _).mp hy) ((V.in_points _).mp hz)
  refine ⟨V.names {y,z},p,(V.names_size _).trans ((card_insert_le _ _).trans (by simp)),
    V.determines (x := x) (P.gen_mono ?_ path)⟩
  have a : (↑R : Set α) ⊆ V.row (V.names R ∪ V.names {y,z}) :=
    (V.includes R).trans (scope_mono subset_union_left)
  have b : (↑({y,z} : Finset α) : Set α) ⊆ V.row (V.names R ∪ V.names {y,z}) :=
    (V.includes {y,z}).trans (scope_mono subset_union_right)
  exact Set.insert_subset (b (mem_insert_self _ _)) (Set.insert_subset
    (b (mem_insert_of_mem (mem_singleton_self _))) a)

end Family
end QIso.Glue
