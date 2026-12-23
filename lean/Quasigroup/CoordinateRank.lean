import Quasigroup.FlatComparison
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear ranks of arbitrary labelled configurations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Module Submodule
universe u v w
variable {X : Type u} [DecidableEq X] (K : Type v) [DivisionRing K]
    {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def coord (f : X → V) (S : Finset X) := Submodule.span K (f '' (S : Set X))

variable (f : X → V)

omit [DecidableEq X] [FiniteDimensional K V] in
theorem coord_mono {S T : Finset X} (sub : S ⊆ T) : coord K f S ≤ coord K f T :=
  span_mono (Set.image_mono sub)

def linearRank : Rank X where
  r S := finrank K (coord K f S)
  mono _ _ e := Submodule.finrank_mono (coord_mono _ _ e)
  cap S := by
    unfold coord
    rw [← coe_image]
    exact (finrank_span_le_card _).trans (by simpa using
      (card_image_le (s := S) (f := f)))
  submod S T := by
    have eq : coord K f (S ∪ T) = coord K f S ⊔ coord K f T := by
      simp only [coord,coe_union,Set.image_union,Submodule.span_union]
    have le : coord K f (S ∩ T) ≤ coord K f S ⊓ coord K f T :=
      le_inf (coord_mono K f inter_subset_left) (coord_mono K f inter_subset_right)
    rw [eq,← Submodule.finrank_sup_add_finrank_inf_eq (coord K f S) (coord K f T)]
    exact Nat.add_le_add_left (Submodule.finrank_mono le) _

theorem linear_has {S : Finset X} {x : X} :
    (linearRank K f).Has S x ↔ f x ∈ coord K f S := by
  change finrank K (coord K f (insert x S)) = finrank K (coord K f S) ↔ _
  constructor
  · intro eq
    rw [Submodule.eq_of_le_of_finrank_le (coord_mono K f (subset_insert x S)) eq.le]
    exact subset_span (Set.mem_image_of_mem _ (mem_insert_self _ _))
  · intro hx
    unfold coord
    rw [coe_insert,Set.image_insert_eq,Submodule.span_insert_eq_span hx]

theorem linear_pair {a b c : X} :
    (linearRank K f).Has {a,b} c ↔ f c ∈ Submodule.span K ({f a,f b} : Set V) := by
  simp only [linear_has,coord,coe_insert,coe_singleton,Set.image_insert_eq,Set.image_singleton]

end QIso.Geometry
