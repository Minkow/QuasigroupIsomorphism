import Quasigroup.BatchRootSolve

/-! Every assignment is charged, even an inconsistent one. The resulting bound also applies to singleton calls used to recover point witnesses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (w : Display U) (r : G) (S : List G)

theorem count_choices : (choices M i).length = Fintype.card α ^ (roots V M i).card := by
  rw [choices,Finset.length_toList,Finset.card_univ,Fintype.card_fun,Fintype.card_coe]

theorem count_tries (h : Cap V M k) :
    (tries U M N i j a m w r S).length ≤ n^k := by
  rw [tries,List.length_map,count_choices]
  have u : Fintype.card α ≤ n := Nat.card_eq_fintype_card.symm.trans_le m.size
  exact (Nat.pow_le_pow_left u _).trans
    (Nat.pow_le_pow_right (by have := m.big; omega) (h i))

def total (L : List (Attempt U M N i j s n c ε)) :=
  L.length + (L.map Attempt.spent).sum

def unit (n c : ℕ) (ε : ℝ) := 1 + ((n+4:ℕ):ℝ)*NameBoard.budget n c ε

omit [Fintype α] in
theorem subtotal (L : List (Attempt U M N i j s n c ε)) :
    (total U M N i j L : ℝ) ≤ (L.length:ℝ) * unit n c ε := by
  induction L with
  | nil => simp [total]
  | cons z L ih =>
    simp only [total,List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul] at *
    have k := z.bound
    unfold unit at *
    linarith

def spent := total U M N i j (tries U M N i j a m w r S)

theorem paid (h : Cap V M k) :
    (spent U M N i j a m w r S : ℝ) ≤ ((n^k:ℕ):ℝ) * unit n c ε :=
  (subtotal U M N i j _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_tries U M N i j a m w r S h))
      (by unfold unit NameBoard.budget; positivity))
end QIso.BatchRoot

