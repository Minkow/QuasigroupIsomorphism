import Quasigroup.KnownSweepTrials

/-! Take the union after all images are considered. Closure of the extension problem justifies the join of the cosets even when the underlying generator presentations differ. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
open Finset
variable {H' : Stage P} {K' : Stage Q}
    (o : Sheet H K) (cert : PointCode.Record o l (Follow.price n (tableZ n ε)))
    (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S) (K' : Stage Q) (a : Ink α)
    (hx : x ∉ H.S)

theorem fresh_exact :
    (Problem.extending o (Problem.inc x u) K' a).Exact
      (fresh law w count room o cert x u K' a hx).value := by
  simp only [fresh,List.map_map]
  apply Problem.union _ (Recorded.value ∘ trial law w count room o cert x u K' a hx)
  intro f
  constructor
  · intro e
    have i : f x ∉ K.S := mt ((o.check _ e.1.1).carries x).mpr hx
    exact ⟨⟨_,i⟩,(trial_iff law w count room o cert x u K' a hx _ f).mpr ⟨e,rfl⟩⟩
  rintro ⟨y,e⟩
  exact ((trial_iff law w count room o cert x u K' a hx y f).mp e).1

theorem fresh_count :
    (fresh law w count room o cert x u K' a hx).book.tries ≤ n ∧
    (fresh law w count room o cert x u K' a hx).book.calls.length ≤ n*(n+2) := by
  have b : (univ.toList (α := {y // y ∉ K.S})).length ≤ n := by
    rw [length_toList,card_univ]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans count
  have i := Book.merge_bound (Recorded.book ∘ trial law w count room o cert x u K' a hx)
    (trial_count law w count room o cert x u K' a hx) univ.toList
  simp only [fresh,List.map_map]
  exact ⟨i.1.trans ((Nat.mul_one _).trans_le b),i.2.trans (Nat.mul_le_mul_right _ b)⟩

end QIso.KnownSweep

