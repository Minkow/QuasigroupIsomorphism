import Quasigroup.CornerBuffer

/-! The root and transport conditions descend along arbitrary
homomorphisms. Generation descends along epimorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
local notation "P" => projection ρ d z

def Covers (d : I → C) : Prop :=
  ∀ U : Subgroup C, (∀ i j, i ≠ j → twoSites d i j ≤ U) → U = ⊤

theorem room [Fintype I] (le : 3 ≤ Fintype.card I) : Three I := by
  intro i j
  by_contra! h
  have m : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro k _
    by_cases w : i = k
    · simp [w]
    simp [h k w]
  have a := Finset.card_le_card m
  rw [Finset.card_univ] at a
  exact (show ¬3 ≤ 2 from by decide) (le.trans (a.trans Finset.card_le_two))

variable {B : Type*} [Group B] (π : C →* B)

theorem map_sites (d : I → C) (i j : I) :
    twoSites d i j ≤ (twoSites (fun u => π (d u)) i j).comap π := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨y,rfl,e⟩
  apply Subgroup.subset_closure
  refine ⟨π y,by simp only [commutatorElement_def,map_mul,map_inv],?_⟩
  rcases e with e|e
  · left
    rw [←map_mul]
    exact e.map π
  right
  rw [←map_inv,←map_mul]
  exact e.map π

theorem Covers.map (h : Covers d) (onto : Function.Surjective π) :
    Covers (fun u => π (d u)) := by
  intro U m
  have b := h (U.comap π) (fun i j e => (map_sites π d i j).trans
    (Subgroup.comap_mono (m _ _ e)))
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,rfl⟩ := onto x
  exact (show y ∈ U.comap π by rw [b]; trivial)

theorem map_swap_word (i j : I) : swapWord (fun i j => π (X i j)) i j = π (swapWord X i j) := by
  simp only [swapWord,map_mul,map_inv]

theorem Arrows.map (a : Arrows d X) : Arrows (fun u => π (d u)) (fun i j => π (X i j)) where
  axis i := by rw [a.axis,map_one]
  member i j e := map_sites π d i j (a.member i j e)
  chain i j k e f g := by
    rw [←a.chain i j k e f g]
    simp only [commutatorElement_def,map_mul,map_inv]
  sameTarget i j k e f g := (a.sameTarget i j k e f g).map π
  sameSource i j k e f g := (a.sameSource i j k e f g).map π
  switch i j := by rw [map_swap_word,←map_mul,a.switch,map_mul]
  reverse i j := by rw [map_swap_word,map_swap_word,←map_inv,a.reverse]
  triangle i j k e f g := by
    simp only [map_swap_word,←map_mul,a.triangle i j k e f g]

end QIso.Corners
