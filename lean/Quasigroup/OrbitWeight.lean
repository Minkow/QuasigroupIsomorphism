import Quasigroup.OrbitRows

/-! The line growth inequality is an inequality on actual table
elements. The exchange rule permits the intersection to be outside A. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {X : Type w} [DecidableEq X] {P : Table α} {A : Finset Ω} {s C M n d : ℕ}
    {D : Stable A s} {S : Finset X} {x : X}

def names (i : X ↪ ↥A) (S : Finset X) : Finset Ω := (S.image i).image Subtype.val

omit [DecidableEq X] in
theorem names_size (i : X ↪ ↥A) (S : Finset X) :
    (names i S).card = S.card := by
  rw [names,card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ i.injective]

@[simp] theorem names_insert (i : X ↪ ↥A) (S : Finset X) (x : X) :
    names i (insert x S) = insert (i x).val (names i S) := by simp [names]

omit [DecidableEq X] in
theorem names_mono (i : X ↪ ↥A) {T : Finset X} (le : S ⊆ T) : names i S ⊆ names i T :=
  image_mono _ (image_mono _ le)

namespace Stable

abbrev marked (D : Stable A s) (cap : n ≤ s) := (D.restricted n cap).rank
abbrev component (D : Stable A s) (cap : n ≤ s) (i : X ↪ ↥A) := (D.marked cap).pull i

theorem component_has (D : Stable A s) (cap : n ≤ s) (i : X ↪ ↥A) (size : S.card < n) :
    (D.component cap i).Has S x ↔ (i x).val ∈ D.F (names i S) :=
  ((D.marked cap).pull_has i S x).trans (D.has_iff cap (card_image_le.trans_lt size))

end Stable

namespace OrbitRows
variable [Fintype X] (H : OrbitRows P D C M) (cap : n ≤ s) (i : X ↪ ↥A)
    (fit : d < n) (bounded : D.Bounded C)

include fit in
theorem growth (S : Finset X) (size : S.card+2 ≤ d) (x y : X) :
    (1+((D.component cap i).lineLabels S x y).card)*(H.row (names i S)).card ≤
      (H.row (names i (insert x (insert y S)))).card := by
  let T := insert x (insert y S)
  let F (a : X) := H.row (insert (i a).val (names i S))
  have small : T.card < n := by
    have := card_insert_le y S
    have := card_insert_le x (insert y S)
    unfold T
    omega
  have len : (names i S).card+1 < s := by rw [names_size]; omega
  have high : (names i T).card < s := by rw [names_size]; omega
  have sub := names_mono i ((subset_insert y S).trans (subset_insert x _))
  obtain ⟨L,on',ct,dist⟩ := (D.component cap i).line_transversal S x y
  rw [← ct]
  apply petals _ _ L F (H.mono high.le sub)
  · exact fun a _ => H.mono ((card_insert_le _ _).trans len.le) (subset_insert _ _)
  · intro a ha
    exact H.within high sub ((D.component_has cap i small).mp (mem_line.mp (on' ha)).2)
  · intro a ha
    exact H.twice (by omega) (mt (D.component_has cap i (S := S) (x := a) (by omega)).mpr
      (mem_line.mp (on' ha)).1)
  intro a ha b hb ne
  have bad := (dist a ha b hb ne).right
  have f := D.component_has cap i (x := b) (S := insert a S)
    (by have := card_insert_le a S; omega)
  rw [names_insert] at f
  exact H.disjoint_new len (i a).property (i b).property (mt f.mpr bad)

def weight :
    (D.component cap i).LineWeight C d where
  m := M
  positive := H.positive
  w S := (H.row (names i S)).card
  lower S hs := H.lower (by rw [names_size]; omega)
  upper S hs := (H.upper bounded (by rw [names_size]; omega)).trans_eq (by rw [names_size])
  grow := fun S h x y _ => H.growth cap i fit S h x y

end OrbitRows
end QIso.Geometry
