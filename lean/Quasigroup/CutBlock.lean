import Quasigroup.CutScalars

/-! A primitive block is read from the kernel of the block permutation. Its image need only have small normal steps from the primitive group. It need not be the primitive group itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

structure Block (G : Type u) [Group G] (m : ℕ) where
  P : Type v
  [group : Group P]
  [finite : Finite P]
  view : G →* P
  boundary : Peel m ⊤ view.range
  R : Subgroup P
  step : Peel m ⊤ R
  tag : R = ⊥ ∨ (Quasi R ∧ m < (center R).index)

attribute [instance] Block.group Block.finite

namespace Block
variable (B : Block.{u,v} G m)

theorem type : Component B.R := by
  rcases B.tag with h|h
  · left
    rw [h]
    infer_instance
  exact Or.inr h.1

theorem fixed : residual m (⊤ : Subgroup B.P) = B.R := by
  rcases B.tag with h|h
  · exact le_antisymm B.step.contains (h.le.trans bot_le)
  exact B.step.same.symm.trans (quasi_block h.1 h.2)

theorem image [Finite G] : (residual m (⊤ : Subgroup G)).map B.view = B.R := by
  rw [project,←MonoidHom.range_eq_map,B.boundary.same,B.fixed]

theorem cost : (B.R.comap B.view).index ≤ B.R.index := by
  rw [index_comap,←relIndex_top_right]
  exact relIndex_le_of_le_right le_top (index_ne _ _)

variable [Finite W]

def drop (f : G →* W) (r : Peel m ⊤ f.range) (k : Peel m (⊤ : Subgroup W) ⊥) :
    Block G m where
  P := W
  view := f
  boundary := r
  R := ⊥
  step := k
  tag := Or.inl rfl

def pick (f : G →* W) (r : Peel m ⊤ f.range) (Y : Subgroup W) (q : Quasi Y)
    (e : Peel m ⊤ Y) : Block G m :=
  if h : m < (center Y).index then
    { P := W, view := f, boundary := r, R := Y, step := e, tag := Or.inr ⟨q,h⟩ }
  else drop f r (e.join (small_block (le_of_not_gt h)))

end Block

end QIso.Cut

