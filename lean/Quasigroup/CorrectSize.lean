import Quasigroup.CorrectTrial

/-! Count the unshortened index set. The two address factors allow one primitive-address witness for every position. A path through the torus has at most nr steps. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


theorem length_bound (x : Address n r) : (path x).length ≤ n*r := by
  have t (L : List (Fin r)) :
      (L.flatMap fun i => List.replicate (x i).val i).length ≤ n*L.length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,
        Nat.mul_succ,add_comm]
      exact Nat.add_le_add ih (ZMod.val_lt _).le
  simpa [path] using t (List.finRange r)

theorem addresses (n r : ℕ) [NeZero n] : Fintype.card (Address n r) = n^r :=
  by simp [Address,ZMod.card]

theorem records (n r k : ℕ) [NeZero n] :
    Fintype.card (Batch n r k) = n^((r+r*r)*k) := by
  simp only [Batch,Coeff,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    pow_mul,pow_add]

variable {X : Type u} [Fintype X] {Z : Type w} [DecidableEq Z]

def comparisons (n r k : ℕ) [NeZero n] (F : X → Z) :=
  Fintype.card X * (univ.image F).card * Fintype.card (Fin r → X) *
    Fintype.card (Batch n r k) * Fintype.card (Address n r)^2

def digits (T d k r : ℕ) := T*d*(r+2) + T*((r+r*r)*k+2*r)

theorem comparisons_le (F : X → Z) (size : Fintype.card X ≤ 2^(T*d)) (base : n ≤ 2^T) :
    comparisons n r k F ≤ 2^digits T d k r := by
  unfold comparisons
  rw [addresses,records,Fintype.card_fun,Fintype.card_fin]
  have j : (univ.image F).card ≤ 2^(T*d) := card_image_le.trans ((card_univ.trans_le size))
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul size j)
    (Nat.pow_le_pow_left size r)) (Nat.pow_le_pow_left base _))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left base r) 2)).trans_eq
  simp only [← pow_mul,← pow_add]
  congr 1
  unfold digits
  ring

end QIso.Correct

