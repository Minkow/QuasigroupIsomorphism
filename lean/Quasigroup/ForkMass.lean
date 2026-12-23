import Quasigroup.FlatCount
import Quasigroup.WitnessBound

/-! Count a fresh apex and two consecutive blocks of witnesses.
The second block may depend on the first one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix
universe u v

theorem tally_pairs {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    {p : X → Prop} {q : X × Y → Prop} {m K : ℕ}
    (lo : ∀ x, p x → m ≤ K*tally (fun y => q (x,y))) :
    m*tally p ≤ K*tally q := by
  have eq : tally q = ∑ x, tally (fun y => q (x,y)) := by
    unfold tally
    simpa only [sum_boole,Nat.cast_id] using
      Fintype.sum_prod_type (fun z : X × Y => if q z then (1:ℕ) else 0)
  rw [eq,mul_sum]
  calc
    _ = ∑ _ ∈ univ.filter p, m := by simp [tally,mul_comm]
    _ ≤ ∑ x ∈ univ.filter p, K*tally (fun y => q (x,y)) :=
      sum_le_sum fun _ h => lo _ (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

namespace Rank
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X}
    {x y t : X} {h l m K A : ℕ} {S E : Finset X}

abbrev Blocks (X : Type u) (h : ℕ) := (Fin h → X) × (Fin h → X)

def joined (w : Blocks X h) := List.ofFn w.2 ++ List.ofFn w.1

omit [Fintype X] [DecidableEq X] in
theorem joined_length (w : Blocks X h) : (joined w).length = 2*h := by
  simp [joined,two_mul]

def Block (R : Rank X) (S E : Finset X) (x t : X) (l : ℕ) (w : Fin h → X) : Prop :=
  R.Adds E (List.ofFn w) ∧ ∃ u : Fin l → X, R.Fan ((List.ofFn w).toFinset ∪ S) x t u

def Abundant (R : Rank X) (h l m A : ℕ) : Prop :=
  ∀ S E : Finset X, S ⊆ E → R.r S = S.card → S.card ≤ h → E.card ≤ h+3 → ∀ x ∈ E, ∀ t ∈ E,
    R.Apart S x t → m^h ≤ A*tally (R.Block S E x t l (h := h))

def JointBlock (R : Rank X) (x y : X) (l : ℕ) (z : X × Blocks X h) : Prop :=
  ∃ u v : Fin l → X, R.Fork ∅ x y z.1 (joined z.2) u v

omit [Fintype X] in
theorem joint_block (tri : R.Triangle ∅ x y t)
    {i j : Fin h → X} (first : R.Block ∅ {x,y,t} x t l i)
    (second : R.Block (List.ofFn i).toFinset ((List.ofFn i).toFinset ∪ {x,y,t}) y t l j) :
    R.JointBlock x y l (t,i,j) := by
  obtain ⟨f,u,hu⟩ := first
  obtain ⟨g,v,hv⟩ := second
  rw [union_empty] at hu
  have e := hu.adds g (R.spans_of_subset subset_union_left)
    (R.member (mem_union_right _ (mem_insert_self _ _)))
    (R.member (mem_union_right _ (by simp)))
  refine ⟨u,v,tri,f.merge g,?_,?_⟩ <;>
    simp only [joined,List.toFinset_append,union_empty] <;> assumption

theorem Abundant.two (dense : R.Abundant h l m A) (tri : R.Triangle ∅ x y t) :
    m^(2*h) ≤ A^2*tally (fun w : Blocks X h => R.JointBlock x y l (t,w)) := by
  let E : Finset X := {x,y,t}
  have size : E.card ≤ 3 := by
    have := card_insert_le x ({y,t} : Finset X)
    have := card_insert_le y ({t} : Finset X)
    have := card_singleton t
    unfold E
    omega
  have first := dense ∅ E (empty_subset _) (by simp) (by simp) (by omega)
    x (by simp [E]) t (by simp [E]) tri.swap.rotate.pair.symm
  have step (i : Fin h → X) (ok : R.Block ∅ E x t l i) :
      m^h ≤ A*tally (fun j : Fin h → X => R.JointBlock x y l (t,i,j)) := by
    let S := (List.ofFn i).toFinset
    have len : S.card ≤ h := by simpa using (List.ofFn i).toFinset_card_le
    have base : R.r S = S.card := by
      have a := ok.1.weaken (empty_subset _)
      rw [Adds,union_empty,empty,add_zero,List.length_ofFn] at a
      exact le_antisymm (R.cap _) (len.trans_eq a.symm)
    have bound := card_union_le S E
    have pair : R.Apart S y t := by
      have p := tri.rotate.pair.symm.adds ok.1 (R.spans_of_subset (empty_subset _))
        (R.member (by simp [E])) (R.member (by simp [E]))
      rw [union_empty] at p
      exact p
    exact (dense S (S ∪ E) subset_union_left base len (by omega)
      y (by simp [E]) t (by simp [E]) pair).trans
        (Nat.mul_le_mul_left A (tally_mono fun _ => joint_block tri ok))
  have rest := tally_pairs (q := fun w : Blocks X h => R.JointBlock x y l (t,w)) step
  rw [two_mul,pow_add,pow_two]
  apply (Nat.mul_le_mul_left _ first).trans
  rw [mul_left_comm, mul_assoc]
  exact Nat.mul_le_mul_left _ rest

theorem Abundant.forks (dense : R.Abundant h l m A) (pair : R.Apart ∅ x y)
    (choices : m ≤ K*tally (fun t => ¬R.Has {x,y} t)) :
    m^(2*h+1) ≤ (K*A^2)*tally (R.JointBlock x y l (h := h)) := by
  have rest := tally_pairs (q := R.JointBlock x y l (h := h))
    (p := fun t => ¬R.Has {x,y} t) (fun _ ht => dense.two (x := x) (y := y) ⟨pair,ht⟩)
  rw [pow_succ]
  apply (Nat.mul_le_mul_left _ choices).trans
  rw [mul_left_comm,mul_assoc]
  exact Nat.mul_le_mul_left _ rest

end Rank
end QIso.Geometry
