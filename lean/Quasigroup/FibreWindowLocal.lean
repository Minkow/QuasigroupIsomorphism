import Quasigroup.ShortSupports
import Quasigroup.Triple
import Quasigroup.BatchSliceGrid

/-! Test the boundary condition on single-coordinate inputs only. The test never constructs a list of vectors in the full product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Gluing Equiv Finset
universe u
open Module Geometry.Prefix
variable {I J : Type u}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)]
    {D : J → Type u} [∀ j, AddCommGroup (D j)] [∀ j, Module (ZMod p) (D j)]
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [Fintype I] [∀ i, Finite (E i)] [DecidableEq I]

def supportTest (A : Finset I) (l : Dual (ZMod p) (Space E)) : Bool :=
  (BatchSlice.list I).all fun i => decide (i ∈ A) ||
    (BatchSlice.list (E i)).all fun x => decide (l (Pi.single i x) = 0)

theorem supported (A : Finset I) (l : Dual (ZMod p) (Space E)) :
    supportTest A l = true ↔ Based A l := by
  simp only [supportTest,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    apply based_of_outside
    intro i hi
    ext x
    exact (h i (BatchSlice.present i)).resolve_left hi x (BatchSlice.present _)
  intro e i _
  by_cases t : i ∈ A
  · exact Or.inl t
  right
  intro x _
  rw [←at_apply,e.outside t]
  rfl

omit [Fintype I] [∀ i, Finite (E i)] in
theorem sum_based (X : Finset (Entry (ZMod p) E)) :
    Based (X.image Sigma.fst) (assemble X) := by
  intro x hx
  rw [assemble,LinearMap.sum_apply]
  apply sum_eq_zero
  intro q h
  rw [on_apply,hx _ (mem_image_of_mem _ h),map_zero]

def short (A : Type u) [Fintype A] (m : ℕ) :=
  ((lists (univ : Finset A) m).image List.toFinset).filter (fun X => X.card ≤ m)

theorem short_spec (A : Type u) [Fintype A] (m : ℕ) (X : Finset A) :
    X ∈ short A m ↔ X.card ≤ m := by
  rw [short,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_image.mpr ⟨X.toList,all_lists m X.toList (by rw [length_toList]; exact h),X.toList_toFinset⟩,h⟩⟩

theorem short_size (A : Type u) [Fintype A] (m : ℕ) :
    (short A m).card ≤ (Nat.card A+1)^m := by
  rw [short,Nat.card_eq_fintype_card]
  exact (card_filter_le _ _).trans (card_image_le.trans (by simpa using lists_bound (univ : Finset A) m))

end QIso.FibreWindow

