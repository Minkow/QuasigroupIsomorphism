import Quasigroup.WindowRunGroup

/-! The output lookup reconstructs a multiplication table on exactly the retained codes, including the trivial group. The proof of feasibility supplies no representatives to the algorithm. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m

omit [Nonempty Ω] in
def readback (m : Models T W X hP) (room : 2*r ≤ W.radius) (hc : W.length r ↑C) :
    Coding W r C where
  feasible := hc
  room := room
  word x := T.lift x.val
  short x := (m.lookup (hc.short x.property)).1
  read x := (m.lookup (hc.short x.property)).2

def output [Fintype G] (m : Models T W X hP) (Q : W.Selection X r)
    (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32) : Coding W r T.finish :=
  m.readback (by have := Q.room; omega) (m.finish Q L hL small).1.1

end Models

end QIso.WindowRun

