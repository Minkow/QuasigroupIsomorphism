import Quasigroup.BatchMemoTable

/-! Sum weights of exactly the entries built for the lookup table. Every nonempty reply retained here has a thinned generating list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchBook
variable [Fintype T] [DecidableEq T] (A : Relation G T)
   (p : Item G T n c ε) (h : A.Correct (erase p)) (S : List G) (all : groupOf S = ⊤)
   (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def cost (L : List (Entry G T n c ε)) := (L.map fun e => e.2.weight).sum

omit [Group G] [Fintype T] [DecidableEq T] in
theorem bound (L : List (Entry G T n c ε)) : (cost L : ℝ) ≤ L.length * fee n c ε := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    rw [cost,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact add_le_add ih x.2.paid

omit [DecidableEq T] in
theorem charge : (cost (table p S member) : ℝ) ≤ (Fintype.card T : ℝ)^2 * fee n c ε := by
  have t := bound (table p S member)
  rw [length,Nat.cast_pow] at t
  exact t

include ok in
theorem short [Finite G] (order : Nat.card G ≤ 2^(6*costLog n*costLog n)) (x y : T)
    {r : G} {L : List G} (e : fetch (table p S member) x y = some (r,L)) :
    L.length ≤ 6*costLog n^2 := by
  rw [fetch_eq] at e
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_two,←Nat.mul_assoc]
  exact (Soluble.short_reply ok _ e).trans order

end QIso.BatchMemo

