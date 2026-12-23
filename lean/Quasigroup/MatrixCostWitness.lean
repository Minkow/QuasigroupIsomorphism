import Quasigroup.JointTrackedKernel
import Mathlib.Data.Finite.Perm

/-! The eight-point action of the symmetric group precludes recovering the short-base order estimate from the number of points alone. -/
noncomputable section
set_option autoImplicit false
namespace QIso.MatrixCost

open Tensor.Problem

abbrev Eight := Equiv.Perm (Fin 8)

def eight : Track 2 3 Eight where
  Ω := Fin 8
  U := List.finRange 8
  ok := by
    intro g _ h
    exact Equiv.ext fun x => h x (by simp)
  points := by rw [Nat.card_fin]; decide
  length := by rw [List.length_finRange]; decide

theorem eight_order : Nat.card Eight = 40320 := by
  rw [Eight,Nat.card_perm,Nat.card_fin]
  decide

theorem no_short (T : Track 2 3 Eight) : 3 < T.U.length := by
  by_contra! short
  have h := T.order short
  rw [eight_order] at h
  exact (by decide : ¬ 40320 ≤ 2^(3*3)) h

theorem size_alone :
    ∃ T : Track.{0,0} 2 3 Eight, Nat.card T.Ω ≤ 2^3 ∧ 2^(3*3) < Nat.card Eight ∧
      3 < T.U.length :=
  ⟨eight,eight.points,by rw [eight_order]; decide,no_short eight⟩

end QIso.MatrixCost

