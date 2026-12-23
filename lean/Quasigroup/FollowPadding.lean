import Quasigroup.FollowRequest

/-! Use one common padding on every unseen point, fixed before any multiplication or color test. The padding leaves a bijection exactly when the visible sets match. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
variable {f g r : Perm α} {x y : α}
variable {S T : Finset α}

def Covers (S T : Finset α) (f : Perm α) := ∀ x, x ∈ S ↔ f x ∈ T

def anchor (S T : Finset α) : Perm α :=
  if u : ∃ f, Covers S T f then u.choose else 1

theorem Covers.anchor_ok (v : Covers S T f) : Covers S T (anchor S T) := by
  have u : ∃ f, Covers S T f := ⟨f,v⟩
  rw [anchor,dif_pos u]
  exact u.choose_spec

def glue (S : Finset α) (f g : Perm α) (v : ∀ x, x ∈ S ↔ f x ∈ T)
    (w : ∀ x, x ∈ S ↔ g x ∈ T) : Perm α where
  toFun x := if x ∈ S then f x else g x
  invFun y := if y ∈ T then f⁻¹ y else g⁻¹ y
  left_inv := by
    intro x
    dsimp only
    by_cases h : x ∈ S
    · rw [if_pos h,if_pos ((v _).mp h),Perm.inv_apply_self]
    rw [if_neg h,if_neg (mt (w _).mpr h),Perm.inv_apply_self]
  right_inv := by
    intro y
    dsimp only
    by_cases h : y ∈ T
    · have i := (v (f⁻¹ y)).mpr (by rwa [Perm.apply_inv_self])
      rw [if_pos h,if_pos i,Perm.apply_inv_self]
    have i : g⁻¹ y ∉ S := by rw [w,Perm.apply_inv_self]; exact h
    rw [if_neg h,if_neg i,Perm.apply_inv_self]

def pad (v : Covers S T f) := glue S f (anchor S T) v v.anchor_ok

theorem pad_in (v : Covers S T f) (i : x ∈ S) : pad v x = f x := if_pos i

theorem pad_out (v : Covers S T f) (i : x ∉ S) : pad v x = anchor S T x := if_neg i

end QIso.Follow

