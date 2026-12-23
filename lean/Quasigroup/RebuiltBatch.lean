import Quasigroup.RebuiltParallel

/-! Retain all proposals in the ledger, including those discarded by a failed cardinality check. The reference list is used to justify the cap. -/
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

structure Batch (D : Config P) (Q : Table α) (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  setup : ℕ
  raw : List (Item D Q l n c ε)

namespace Batch
variable (B : Batch D Q l n c ε) (t : Tally.Batch D Q)

def Fits := B.setup = t.setup ∧ List.Forall₂ Item.Fits B.raw t.raw

def release (k : ℕ) :=
  let xs := B.raw.map Item.view
  if xs.length ≤ k then xs else []

def fee := 1+B.setup+(B.raw.map Item.charge).sum

def book := Book.merge (B.raw.map Item.book)

def empty : Batch D Q l n c ε := ⟨0,[]⟩

def one (u : View D Q) : Batch D Q l n c ε := ⟨0,[Item.plain u 0]⟩

theorem empty_fits : (empty (D := D) (Q := Q) (l := l) (n := n) (c := c) (ε := ε)).Fits
    Tally.Batch.empty := ⟨rfl,.nil⟩

theorem one_fits (u : View D Q) : (one (l := l) (n := n) (c := c) (ε := ε) u).Fits
    (Tally.Batch.one u) := ⟨rfl,.cons (Item.fits_plain u 0) .nil⟩

variable {B t} (r : B.Fits t)
include r

theorem Fits.released (k : ℕ) : List.Forall₂ Replaces (B.release k) (t.release k) := by
  have m := views r.2
  simp only [release,Tally.Batch.release,equal_length m]
  split
  · exact m
  exact .nil

theorem Fits.bounded (h : t.Good s l n (tableZ n ε)) :
    B.fee ≤ Tally.allowance n (tableZ n ε) := by
  have lim := (equal_length r.2).trans_le h.2.1
  have per (a) (ha : a ∈ B.raw) : a.charge ≤ Tally.load n (tableZ n ε) := by
    obtain ⟨u,i,p⟩ := forward r.2 a ha
    exact p.2 (h.2.2 _ i).1
  exact Nat.add_le_add (Nat.add_le_add_left (r.1.trans_le h.1) _)
    ((Miller.Count.sum B.raw Item.charge per).trans (Nat.mul_le_mul_right _ lim))

end Batch

end QIso.Rebuilt

