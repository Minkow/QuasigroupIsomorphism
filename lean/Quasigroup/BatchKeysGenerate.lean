import Quasigroup.BatchKeysLift
import Quasigroup.Cocycle

/-! The local lists and the lifted base generators suffice. This proof never iterates over all elements of a product kernel or over all base elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)
variable (u : Image U f n)

def full := keys U f (above U f a m d w top low u) ++ pieces U f (grid U f a m d w top low)

theorem generates : groupOf (full U f a m d w top low u) = U.single (paint P f) := by
  let L := above U f a m d w top low u
  let B := grid U f a m d w top low
  have eq : {x | x ∈ full U f a m d w top low u} =
      {x | x ∈ keys U f L} ∪ {x | x ∈ pieces U f B} :=
    Set.ext (fun _ => List.mem_append)
  rw [groupOf,eq]
  exact Gluing.generate_lifts (proj G α) (U.single (paint P f)) _ _
    (acts _ _ L) (onto U f a m d w top low u) (kernel U f a m d w top low)

theorem count :
    (full U f a m d w top low u).length ≤ 6*costLog n^2 + n*n^k := by
  rw [full,List.length_append,keys,List.length_map,above,List.length_map,List.length_attach]
  exact Nat.add_le_add u.short (length U f a m d w top low)

def spent (L : List (Lift U f n c ε)) := (L.map Lift.cost).sum

omit [Fintype α] in
theorem bound (L : List (Lift U f n c ε)) :
    (spent U f L:ℝ) ≤ L.length * (n * fee n (BatchFee.step c) ε) := by
  induction L with
  | nil => simp [spent]
  | cons x L ih =>
    rw [spent,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add ih x.paid

theorem lifted_cost :
    (spent U f (above U f a m d w top low u):ℝ) ≤
      ((6*costLog n^2:ℕ):ℝ) * (n * fee n (BatchFee.step c) ε) := by
  apply (bound U f _).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold fee; positivity)
  rw [above,List.length_map,List.length_attach]
  exact Nat.cast_le.mpr u.short

end QIso.BatchKeys

