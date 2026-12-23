import Quasigroup.PlotMove
import Quasigroup.SparsePredict

/-! The predictor stored in a reconstruction consists of cyclic quadratic functions and a scalar dictionary. No conditional means or original color table are used by its evaluator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Fourier.Predictor Shifts

structure Key (s : Shape.{u}) (Z : Type v) where
  m : ℕ
  positive : 0 < m
  k : ℕ
  q : Fin k → Cell s → ZMod m
  linear : ∀ i x y z, defect (q i) (x+y) z = defect (q i) x z + defect (q i) y z
  lookup : (Fin k → ZMod m) → Z

namespace Key
variable (a : Key s Z)

def evaluate (x : Cell s) := a.lookup (fun i => a.q i x)

def push (e : Move s t) : Key t Z where
  m := a.m
  positive := a.positive
  k := a.k
  q i y := a.q i (e.act.symm y)
  linear i x y z := by
    have v (x y : Cell t) : defect (fun u => a.q i (e.act.symm u)) x y =
        defect (a.q i) (e.act.symm x) (e.act.symm y) := by simp only [defect,map_add]
    rw [v,v,v,map_add,a.linear]
  lookup := a.lookup

theorem transport (e : Move s t) (x : Cell s) :
    (a.push e).evaluate (e.act x) = a.evaluate x := by simp [evaluate,push]

variable {n k : ℕ} [NeZero n] {Γ : Set (Pair n (Cell s))} {M : AddSubgroup (Form (Cell s))}

theorem biadditive {w : Pair n (Cell s)} (h : Fits w) (x y z) :
    defect w.1 (x+y) z = defect w.1 x z + defect w.1 y z := by
  apply primitive_inj
  rw [AddChar.map_add_eq_mul,h,h,h,AddChar.map_add_eq_mul]

def build (h : Γ ⊆ valid n M) (c : Fin k → Option Γ)
    (d : (Fin k → ZMod n) → Z) : Key s Z where
  m := n
  positive := NeZero.pos n
  k := k
  q i := (entry Γ (c i)).1
  linear i := by
    have b : entry Γ (c i) ∈ valid n M := by
      cases c i with
      | none => exact (valid n M).zero_mem
      | some x => exact h x.property
    exact biadditive b.2
  lookup := d

theorem evaluate_build (h : Γ ⊆ valid n M) (c : Fin k → Option Γ)
    (d : (Fin k → ZMod n) → Z) (x : Cell s) :
    (build h c d).evaluate x = d (values c x) := rfl

end Key

end QIso.Plot

