import Quasigroup.SignedRootList
import Quasigroup.SignedPerfect
import Quasigroup.SignedPairs
import Mathlib.Tactic.Linarith

/-! At rank at least seven the list of signed roots has at most four entries per natural vector, including the terms discarded as identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Short Signed Detection Parabolic
universe u v w
variable {G : Type u} [Group G] {K : Type v} [Field K] [Finite K]
    {I : Type w} [Fintype I] [DecidableEq I] {s : Shape K}
    [DistribMulAction G (V I K)] {F : Component s I G} {form : Bool}
    {k : ℕ}
set_option maxHeartbeats 1020000

structure Roots (H : Subgroup G) (k : ℕ) where
  main : List G
  big : List G
  subset : groupOf main = H
  full : groupOf big = ⊤
  first : main.length ≤ 4*k
  second : big.length ≤ 4*k
  wide : 2 ≤ k

theorem rank_bound (n q : ℕ) (h : 7 ≤ n) (ge : 2 ≤ q) : n^2*q ≤ q^n := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : 7^2 ≤ q^6 := le_trans (by decide : 7^2 ≤ 2^6) (Nat.pow_le_pow_left ge _)
    exact Nat.mul_le_mul_right q e |>.trans_eq (pow_succ _ 6).symm
  | succ n h ih =>
    rw [pow_succ q]
    have v : (n+1)^2 ≤ n^2*2 := by nlinarith
    exact (Nat.mul_le_mul_right q v).trans (by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul ih ge)

variable (h : HasRoots F form Set.univ) (rank : Nat.card K ^ Fintype.card I ≤ k)
    (large : 7 ≤ Fintype.card I)

include rank large in
theorem list_bound (J : Set I) (r : HasRoots F form J) : r.list.length ≤ 4*k := by
  rw [r.list_length,mul_assoc]
  apply Nat.mul_le_mul_left
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  have l : J.ncard ≤ Fintype.card I := by
    rw [←Nat.card_eq_fintype_card]
    exact Set.ncard_le_card J
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2)).trans
    ((rank_bound _ _ large q).trans rank)

include rank large in
def roots (top : F.region form Set.univ = ⊤) (J : Set I) :
    Roots (F.region form J) k :=
  let r := h.restrict (Set.subset_univ J)
  ⟨r.list,h.list,r.generates,h.generates.trans top,
    list_bound rank large _ r,list_bound rank large _ h,
    (show 2 ≤ Nat.card K from Finite.one_lt_card).trans
      ((Nat.le_self_pow (by omega : Fintype.card I ≠ 0) _).trans rank)⟩

end QIso.CutRouter

