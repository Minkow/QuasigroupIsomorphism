import Quasigroup.WindowRunArithmetic

/-! Use the retained finite codes themselves as group elements. Every operation takes a short word from the dictionary, performs one operation, and reads the resulting code. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}

structure Coding (W : Window G) (r : ℕ) (C : Finset G) where
  feasible : W.length r ↑C
  room : 2*r ≤ W.radius
  word : ↥C → G
  short : ∀ x, W.size (word x) ≤ r
  read : ∀ x, W.view (word x) = x.val

namespace Coding
variable (c : Coding W r C)

theorem valid (x : ↥C) : W.size (c.word x) ≤ W.radius :=
  (c.short x).trans (by have := c.room; omega)

theorem added (x y : ↥C) : W.size (c.word x + c.word y) ≤ W.radius :=
  (W.add _ _).trans ((Nat.add_le_add (c.short x) (c.short y)).trans (by
    have := c.room; omega))

theorem seen (x : ↥C) : W.view (c.word x) ∈ (↑C : Set G) := by
  rw [c.read]; exact x.property

def sum (x y : ↥C) : ↥C :=
  ⟨W.view (c.word x+c.word y),c.feasible.plus_mem (by have := c.room; omega)
    (c.valid x) (c.valid y) (c.seen x) (c.seen y)⟩

def origin : ↥C := ⟨W.view 0,c.feasible.zero⟩

theorem inverse_mem {A : Set G} (h : W.length r A) (hr : r ≤ W.radius)
    {x : G} (hx : W.size x ≤ W.radius) (e : W.view x ∈ A) : W.view (-x) ∈ A := by
  obtain ⟨_,_,_,S,rfl⟩ := h
  obtain ⟨i,hi⟩ := (S.code_iff _).mp e
  exact ⟨-i,(S.neg_eq hr i).trans ((W.negate ((S.short i).trans hr) hx).mpr hi)⟩

def inverse (x : ↥C) : ↥C :=
  ⟨W.view (-c.word x),inverse_mem c.feasible (by have := c.room; omega)
    (c.valid x) (c.seen x)⟩

theorem read_sum (x y : ↥C) : W.view (c.word (c.sum x y)) = W.view (c.word x + c.word y) :=
  c.read _

theorem read_zero : W.view (c.word c.origin) = W.view 0 := c.read _

theorem read_neg (x : ↥C) : W.view (c.word (c.inverse x)) = W.view (-c.word x) := c.read _

end Coding

end QIso.WindowRun

