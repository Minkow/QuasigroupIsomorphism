import Quasigroup.MarkedRank

/-! Naturality of the circuit graph, its connected components and
the component contraction used to start the geometry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y} (u : R.Rename N)
    {S : Finset X} {x y : X} {j k : ℕ}

theorem circuit (c : R.Circuit S) : N.Circuit (S.image u.e) := by
  constructor
  · rw [← u.rank,card_image_of_injective _ u.e.injective]
    exact c.dep
  intro T h
  have le := image_mono u.e.symm h.1
  simp [image_image] at le
  have lt : T.card < S.card := by
    simpa [card_image_of_injective _ u.e.injective] using card_lt_card h
  have sub : T.image u.e.symm ⊂ S := ⟨le,
    fun rev => lt.not_ge ((card_le_card rev).trans card_image_le)⟩
  rw [u.symm.rank]
  exact (c.minimal _ sub).trans (card_image_of_injective _ u.e.symm.injective)

theorem edge (h : R.Edge k x y) : N.Edge k (u.e x) (u.e y) := by
  obtain ⟨ne,C,c,a,b,size⟩ := h
  exact ⟨u.e.injective.ne ne,_,u.circuit c,mem_image_of_mem _ a,mem_image_of_mem _ b,
    card_image_le.trans size⟩

theorem apart (S : Finset X) (x y : X) :
    R.Apart S x y ↔ N.Apart (S.image u.e) (u.e x) (u.e y) := by
  rw [apart_iff,apart_iff,u.rank,u.rank S,image_insert,image_insert]

theorem nearby (k : ℕ) (x y : X) : R.Neighbor k x y ↔ N.Neighbor k (u.e x) (u.e y) := by
  have a := u.apart ∅ x y
  rw [image_empty] at a
  refine and_congr ⟨u.edge,fun h => ?_⟩ a
  simpa [symm] using u.symm.edge h

theorem route (h : R.Route k x y j) : N.Route k (u.e x) (u.e y) j := by
  induction h with
  | nil => exact .nil
  | step _ e ih => exact .step ih (u.edge e)

theorem connected (k : ℕ) (x y : X) :
    R.Connected k x y ↔ N.Connected k (u.e x) (u.e y) := by
  constructor
  · rintro ⟨j,h⟩; exact ⟨j,u.route h⟩
  rintro ⟨j,h⟩
  exact ⟨j,by simpa [symm] using u.symm.route h⟩

def restriction {T : Finset Y} (w : Marked S T) (eq : w.e = u.e) :
    (R.pull (inclusion S)).Rename (N.pull (inclusion T)) where
  e := w.sub
  rank U := by
    change R.r (U.image Subtype.val) = N.r ((U.image w.sub).image Subtype.val)
    rw [u.rank,w.sub_image,eq]

variable [Fintype X] [Fintype Y]

theorem part (k : ℕ) (x : X) :
    (R.part k x).image u.e = N.part k (u.e x) := by
  ext y
  obtain ⟨z,rfl⟩ := u.e.surjective y
  simp [mem_part,u.connected]

def partRank (k : ℕ) (x : X) : (R.pull (inclusion (R.part k x))).Rename
    (N.pull (inclusion (N.part k (u.e x)))) :=
  u.restriction ⟨u.e,u.part k x⟩ rfl

end QIso.Geometry.Rank.Rename
