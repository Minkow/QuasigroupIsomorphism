import Quasigroup.RebuiltBatch
import Quasigroup.TallyReceipt

/-! The per-vertex certificate keeps the actual ordinary requests, all failed attempts, and the inner work of each position solver and every attempted name comparison. Its axis list obeys the path bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000

structure Report (α : Type u) [Fintype α] (s : Stack.Scale) (n c : ℕ) (ε : ℝ) where
  axes : List Axis.{u}
  record : Book α axes n c ε
  names : ℕ
  fee : ℕ
  priced : (names:ℝ) ≤ fee * BatchVisit.rate n c ε
  bound : fee ≤ Tally.allowance n (tableZ n ε)
  includes : record.tries + record.calls.length ≤ fee
  slots : Tally.Registers s n axes
  volume : Carry.volume axes ≤ 2 * Real.logb 2 n

variable (b : Agenda.Setup α n (tableZ n ε) s)
include b in
theorem registers {d : ℝ} (f : Follow.Fits s d l) (h : d ≤ s.d) : Tally.Registers s n l := by
  obtain ⟨v,a,p⟩ := f.total h
  exact ⟨a,(rank_bound l).trans v,(weighted l).trans_le v,
    Carry.positions l n b.positive (b.d_eq ▸ v),(distinct l).trans p⟩

theorem Batch.included (B : Batch D Q l n c ε) :
    B.book.tries + B.book.calls.length ≤ B.fee := by
  have step (xs : List (Item D Q l n c ε)) :
      (Book.merge (xs.map Item.book)).tries + (Book.merge (xs.map Item.book)).calls.length ≤
        (xs.map Item.charge).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [List.map_cons,Book.merge,Book.add,List.length_append,List.sum_cons,Item.charge]
      omega
  exact (step B.raw).trans (Nat.le_add_left _ _)

def Batch.names (B : Batch D Q l n c ε) := (B.raw.map (fun i => i.names.amount)).sum

theorem Batch.priced (B : Batch D Q l n c ε) :
    (B.names:ℝ) ≤ B.fee * BatchVisit.rate n c ε := by
  have p : 0 ≤ BatchVisit.rate n c ε := by unfold BatchVisit.rate NameBoard.budget; positivity
  have step (xs : List (Item D Q l n c ε)) :
      (((xs.map (fun i => i.names.amount)).sum:ℕ):ℝ) ≤
        (xs.map Item.charge).sum * BatchVisit.rate n c ε := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
      have z : 1 ≤ x.charge := by unfold Item.charge; omega
      exact add_le_add (x.names.paid.trans (le_mul_of_one_le_left p (by exact_mod_cast z))) ih
  exact (step B.raw).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) p)

def Batch.report (B : Batch D Q l n c ε) (p : B.fee ≤ Tally.allowance n (tableZ n ε))
    {d : ℝ} (f : Follow.Fits s d l) (h : d ≤ s.d) : Report α s n c ε :=
  ⟨l,B.book,B.names,B.fee,B.priced,p,B.included,registers b f h,by rw [← b.d_eq]; exact (f.total h).1⟩

def leaf (c : ℕ) : Report α s n c ε :=
  let f := Follow.Fits.empty.{u} s (le_refl (0 : ℝ))
  ⟨[],Book.empty,0,1,by rw [Nat.cast_zero]; unfold BatchVisit.rate NameBoard.budget; positivity,
    by unfold Tally.allowance; omega,by exact Nat.zero_le _,
    registers b f s.dpos.le,by rw [← b.d_eq]; exact (f.total s.dpos.le).1⟩

end QIso.Rebuilt

