import Quasigroup.SignedPad

/-! Padding preserves the field-valued form and intertwines every
signed root, with no enumeration of the active set. -/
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

omit [DecidableEq I] in
theorem fill_half (s : Shape K) (x y : C → K) :
    s.half (fill C x) (fill C y) = s.half x y := by
  unfold Shape.half dotProduct
  symm
  apply Fintype.sum_of_injective (fun i : C => i.val) Subtype.val_injective
  · intro i m
    have n : i ∉ C := fun t => m ⟨⟨i,t⟩,rfl⟩
    simp [fill,n]
  intro i
  simp [fill]

omit [DecidableEq I] in
theorem pad_form (s : Shape K) (v w : V C K) :
    s.form (pad K C v) (pad K C w) = s.form v w := by
  change s.half (fill C v.1) (fill C w.2) - s.η * s.half (fill C v.2) (fill C w.1) = _
  rw [fill_half,fill_half]
  rfl

omit [Fintype I] in
theorem pad_atom (d : Side) (i : C) (x : K) :
    pad K C (atom d i x) = atom d i.val x := by
  apply rows
  intro e k
  rcases eq_or_ne k i.val with rfl|ne
  · rw [pad_row]
    cases e <;> cases d <;> first | rw [row_self,row_self] | rfl
  rw [row_away _ _ ne]
  by_cases m : k ∈ C
  · have n : (⟨k,m⟩ : C) ≠ i := fun eq => ne (congrArg Subtype.val eq)
    exact (pad_row e ⟨k,m⟩ _).trans (row_away _ _ n _)
  exact pad_off e m _

theorem pad_push (s : Shape K) (d e : Side) (i j : C) (x : K) (z : V C K) :
    pad K C (push s d i (atom e j x) z) =
      push s d i.val (atom e j.val x) (pad K C z) := by
  rw [push_atom,push_atom,map_add,map_add,pad_atom,pad_atom,pad_row,pad_row]

end QIso.Signed
