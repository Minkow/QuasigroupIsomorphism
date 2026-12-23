import Quasigroup.KnownSweepFresh

/-! Install a new small sheet after one root insertion. A redundant root still checks the point constraints. -/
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

def choices :=
  if i : x ∈ H.S then renew law w count room o cert K' a
  else fresh law w count room o cert x u K' a i

theorem choices_exact :
    (Problem.extending o (Problem.inc x u) K' a).Exact
      (choices law w count room o cert x u K' a).value := by
  unfold choices
  split
  next i =>
    have t := Problem.choices_exact o x u K' a
    rw [Problem.choices,dif_pos i] at t
    exact fun f => (t f).trans (renew_iff law w count room o cert K' a f).symm
  exact fresh_exact _ _ _ _ _ _ _ _ _ _ _

def single : Recorded α l n c ε (Sheet H' K') :=
  let r := choices law w count room o cert x u K' a
  ⟨(Problem.extending o (Problem.inc x u) K' a).install r.value
    (choices_exact law w count room o cert x u K' a),r.book⟩

theorem single_iff (f : Perm α) :
    f ∈ (single law w count room o cert x u K' a).value.data.read.accepts ↔
      f ∈ o.data.read.accepts ∧ Rows H' K' a f :=
  (Problem.extending o (Problem.inc x u) K' a).result
    (choices_exact law w count room o cert x u K' a) f

theorem single_count :
    (single law w count room o cert x u K' a).book.tries ≤ n ∧
    (single law w count room o cert x u K' a).book.calls.length ≤ n*(n+2) := by
  dsimp only [single]
  unfold choices
  split
  · have t := renew_count law w count room o cert K' a
    exact ⟨t.1.trans_le (Nat.zero_le _),t.2.trans (by nlinarith [w.big])⟩
  exact fresh_count _ _ _ _ _ _ _ _ _ _ _

end QIso.KnownSweep

