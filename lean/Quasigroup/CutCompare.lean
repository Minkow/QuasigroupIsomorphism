import Quasigroup.CutDistinct

/-! Equal keys can be detected by checking commutators of generators. No simple quotient has to be constructed to perform the test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

theorem center_image (i : I) (c : (π i).range ≤ center (X i)) :
    scalar π i = ⊤ :=
  top_unique fun x _ => c ⟨x,rfl⟩

include q onto

omit q onto in
theorem proper_center {i : I} (a : scalar π i ≠ ⊤) :
    ¬ (⊤ : Subgroup (X i)) ≤ center (X i) := by
  exact fun b => a (center_image π i (le_top.trans b))

theorem compare {i : I} (a : scalar π i ≠ ⊤) (j : I) :
    scalar π i = scalar π j ↔ (π j).ker ≤ scalar π i := by
  constructor
  · intro e
    rw [e]
    exact ker_le_comap _ _
  intro e
  apply coincidence π q onto i j
  intro t
  exact proper_center π a (t.ge.trans (map_le_iff_le_comap.mpr e))

theorem killed {i : I} : scalar π i = ⊤ ↔ (π i).ker = ⊤ := by
  constructor
  · intro h
    haveI := trivial_row π q onto h
    exact top_unique (fun x _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _))
  exact fun e => top_unique (e.ge.trans (ker_le_comap _ _))

omit q in
theorem commuting (i : I) (x : G) :
    x ∈ scalar π i ↔ ∀ g, π i g * π i x = π i x * π i g := by
  change π i x ∈ center (X i) ↔ _
  rw [mem_center_iff]
  exact ⟨fun h g => h _,fun h y => by obtain ⟨g,rfl⟩ := onto i y; exact h g⟩

end QIso.Cut

