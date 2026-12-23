import Quasigroup.SignedExpansion

/-! An explicit additive projection onto the active signed pairs.
It is defined over every finite extension without a choice of prime-field basis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

def mask (K : Type u) [Field K] (C : Set I) : V I K →+ V I K where
  toFun z := (fun i => if i ∈ C then z.1 i else 0,fun i => if i ∈ C then z.2 i else 0)
  map_zero' := by ext i <;> simp
  map_add' u v := by ext i <;> by_cases m : i ∈ C <;> simp [m]

omit [Fintype I] [DecidableEq I] in
theorem mask_row (C : Set I) (d : Side) (i : I) (z : V I K) :
    row d i (mask K C z) = if i ∈ C then row d i z else 0 := by cases d <;> rfl

omit [Fintype I] in
theorem mask_atom (C : Set I) (d : Side) (i : I) (x : K) :
    mask K C (atom d i x) = if i ∈ C then atom d i x else 0 := by
  apply rows
  intro e j
  rw [mask_row]
  rcases eq_or_ne j i with rfl|ne
  · split <;> simp
  rw [row_away _ _ ne]
  split <;> split <;> first | rw [row_away _ _ ne] | rw [map_zero]

theorem mask_mem (C : Set I) (z : V I K) : mask K C z ∈ band K (whole C pos) := by
  refine by_atoms (fun u => mask K C u ∈ band K (whole C pos)) ?_ ?_ ?_ z
  · simp only [map_zero,AddSubgroup.zero_mem]
  · intro x y a b
    rw [map_add]
    exact AddSubgroup.add_mem _ a b
  intro d i x
  rw [mask_atom]
  split
  · exact (axis (L := whole C pos) (d := d) (i := i) ‹i ∈ C› x).property
  exact AddSubgroup.zero_mem _

omit [Fintype I] in
theorem mask_id (b : band K (whole C pos)) : mask K C b.val = b.val := by
  apply band_induction (P := fun z => mask K C z = z) _ (map_zero _) _ _ b
  · intro d i m x
    rw [mask_atom,if_pos (show i ∈ C from m)]
  · intro x y a t
    rw [map_add,a,t]
  intro x a
  rw [map_neg,a]

def masked (K : Type u) [Field K] (C : Set I) :
    V I K →+ band K (whole C pos) :=
  (mask K C).codRestrict _ (mask_mem C)

end QIso.Signed
