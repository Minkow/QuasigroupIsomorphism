import Supplement.Index.BinaryTwo
import Supplement.Index.Labels

/-!
# The two-row rectangle

Column operations act on both rows, and one row can be added to
the other. In the binary case the column bound alone would lose
too much, so we use both rows.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j k l
variable {K : Type k} {I : Type i} {W : Type j} {Y : Type l} [Field K]
variable (R : Bool → I → K → G)
namespace Root


def ColumnMoves : Prop := ∀ (i j : I), i ≠ j → ∀ a : K, ∃ g : G,
    (∀ b t, g * R b j t * g⁻¹ = R b j t * R b i (a*t)) ∧
    ∀ b k, k ≠ j → ∀ t, g * R b k t * g⁻¹ = R b k t

def RowMoves : Prop := ∀ b : Bool, ∃ g : G,
    (∀ i t, g * R b i t * g⁻¹ = R b i t) ∧
    ∀ i t, g * R (!b) i t * g⁻¹ = R (!b) i t * R b i t

def row (b : Bool) (w : Space R X Z) (i : I) := label R b w i 1

variable {R}

theorem ColumnMoves.both (h : ColumnMoves R) (w : Space R X Z)
    (i j : I) (n : i ≠ j) (a : K) :
    ∃ v : Space R X Z, ∀ b, (∀ t, label R b v j t = label R b w j t * label R b w i (a*t)) ∧
      ∀ k, k ≠ j → label R b v k = label R b w k := by
  obtain ⟨g,p,q⟩ := h i j n a
  have m : Normalizes R g := by
    intro b k t
    by_cases e : k = j
    · rw [e,p]
      exact (group R).mul_mem (entry _ _ _ _).property (entry _ _ _ _).property
    rw [q b k e t]
    exact (entry _ _ _ _).property
  obtain ⟨v,e⟩ := move m w
  exact ⟨v,fun b => ⟨fun t => e.product (p b t),fun k u => funext fun t =>
    e.single (q b k u t)⟩⟩

theorem ColumnMoves.single (h : ColumnMoves R) (b : Bool) :
    Columns (label R b (X := X) (Z := Z)) := by
  intro w i j n a
  obtain ⟨v,e⟩ := h.both w i j n a
  exact ⟨v,e b⟩

theorem ColumnMoves.binary (h : ColumnMoves R) (b : Bool) :
    Binary.Acts (row R b (X := X) (Z := Z)) (row R (!b)) := by
  intro w i j n
  obtain ⟨v,e⟩ := h.both w i j n 1
  refine ⟨v,?_,?_,fun k t => congrFun ((e _).2 k t) 1,fun k t => congrFun ((e _).2 k t) 1⟩
  · simpa [row] using (e b).1 1
  · simpa [row] using (e (!b)).1 1

theorem RowMoves.binary (h : RowMoves R) (b : Bool) :
    Binary.Adds (row R b (X := X) (Z := Z)) (row R (!b)) := by
  intro w
  obtain ⟨g,p,q⟩ := h b
  have m : Normalizes R g := by
    intro c k t
    by_cases e : c = b
    · rw [e,p]
      exact (entry _ _ _ _).property
    have u : c = !b := Bool.eq_not_of_ne e
    rw [u,q]
    exact (group R).mul_mem (entry _ _ _ _).property (entry _ _ _ _).property
  obtain ⟨v,e⟩ := move m w
  exact ⟨v,funext fun i => e.single (p i 1),funext fun i => e.product (q i 1)⟩

end Root
end QIso.Supplement.Index
