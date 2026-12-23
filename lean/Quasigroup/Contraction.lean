import Quasigroup.FlatSpan

/-! A contraction uses only the underlying finite-set rank. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] (R : Rank X) {S T U : Finset X} {x : X} {V : List X}

def cut (R : Rank X) (S : Finset X) : Rank X where
  r T := R.r (T ∪ S) - R.r S
  mono _ _ h := Nat.sub_le_sub_right (R.mono (union_subset_union h (Subset.refl _))) _
  cap T := by
    rw [union_comm]
    exact Nat.sub_le_iff_le_add'.mpr (R.union_bound S T)
  submod T U := by
    have h := R.submod (T ∪ S) (U ∪ S)
    rw [show T ∪ S ∪ (U ∪ S) = T ∪ U ∪ S by
      rw [← union_assoc,union_right_comm T S U,union_assoc _ S S,union_idempotent],
      ← inter_union_distrib_right] at h
    have g (A : Finset X) := R.mono (show S ⊆ A ∪ S from subset_union_right)
    have := g (T ∪ U)
    have := g (T ∩ U)
    omega

theorem cut_rank (S T : Finset X) : (R.cut S).r T + R.r S = R.r (T ∪ S) :=
  Nat.sub_add_cancel (R.mono subset_union_right)

@[simp] theorem cut_empty : R.cut ∅ = R := by
  have e := R.empty
  cases R
  simp only at e
  simp [cut,e]

theorem cut_cut (S T : Finset X) : (R.cut S).cut T = R.cut (T ∪ S) := by
  have eq : ((R.cut S).cut T).r = (R.cut (T ∪ S)).r := by
    funext U
    apply Nat.add_right_cancel (m := R.r (T ∪ S))
    rw [cut_rank,← R.cut_rank S T,← add_assoc,cut_rank,cut_rank,union_assoc]
  cases e : (R.cut S).cut T
  cases f : R.cut (T ∪ S)
  rw [e,f] at eq
  simp only at eq
  cases eq
  rfl

@[simp] theorem cut_has (S T : Finset X) (x : X) :
    (R.cut S).Has T x ↔ R.Has (T ∪ S) x := by
  rw [Has,Has,← Nat.add_right_cancel_iff (n := R.r S),cut_rank,cut_rank,insert_union]

@[simp] theorem cut_spans (S T U : Finset X) :
    (R.cut S).Spans T U ↔ R.Spans (T ∪ S) U := by simp only [Spans,cut_has]

@[simp] theorem cut_adds (S T : Finset X) (V : List X) :
    (R.cut S).Adds T V ↔ R.Adds (T ∪ S) V := by
  rw [Adds,Adds,← Nat.add_right_cancel_iff (n := R.r S),cut_rank,add_assoc,cut_rank,union_assoc]

end QIso.Geometry.Rank
