import Quasigroup.ScoreObserve
import Quasigroup.GreedyQuadratic

/-! Generate all starting tables by the greedy scalar procedure. No solution of a global system is required after the diagonal check. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)
variable {M : AddSubgroup (Form G)}

open Greedy
variable [DecidableEq G] (l : List G)

def first (n : ℕ) [NeZero n] [Module (ZMod n) G] (l : List G) (B : Form G) : G → ZMod n :=
  if s : B = transpose B then values (Sym.scalar n B s) l else 0

def start (good : Regular n M) (full : ∀ x, x ∈ l) : Origin n M where
  seed B := first n l B.val
  sound B s := by
    let d := Sym.scalar n B.val s
    have h := value_eq d l (good _ B.property s) full
    rw [first,dif_pos s]
    intro x y
    change primitive n (values d l (x+y) - values d l x - values d l y) = B.val y x
    rw [h x y,show values d l x+values d l y+d.form x y-values d l x-values d l y =
      d.form x y by abel,d.commute]
    exact eval_row _ _

theorem start_count (good : Regular n M) (B : M) (s : B.val = transpose B.val) :
    rounds (Sym.scalar n B.val s) l ≤ (Fintype.card G).log2 :=
  small _ _ (good _ B.property s)

theorem same_pool (good : Regular n M) (full : ∀ x, x ∈ l)
    (L : List G) (all : ∀ x, x ∈ L) (b : ℕ) :
    pool F (start l good full) b = pool F (start L good all) b :=
  independent F _ _ _

end QIso.Fourier.Score

