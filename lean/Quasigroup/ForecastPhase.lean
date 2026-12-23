import Quasigroup.ForecastCarry

/-! A failed cyclic word is retained only if additive. The full list is preserved even when the starting quadratic lifts are constructed in different orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Energy Cluster
variable {X : Type s} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y] {n : ℕ}
open Predictor Score
variable [NeZero n] [Module (ZMod n) X] [Module (ZMod n) Y]
  (E : X ≃+ Y) {D : AddSubgroup (Form X)} {D' : AddSubgroup (Form Y)}
  (a : Reindex.Aligned E D D') {C : Type i} [Fintype C] {Z : Type j}
  (enc : Z ↪ (C → Bool)) (f : X → Z) (f' : Y → Z)
  (same : ∀ x, f' (E x) = f x)
  [DecidableEq X] [DecidableEq Y]
  (xs : List X) (us : List Y) (fx : ∀ x, x ∈ xs) (fu : ∀ y, y ∈ us)

def words (n : ℕ) [NeZero n] [Module (ZMod n) X] (D : AddSubgroup (Form X)) (m : ℕ) :=
  if r : Regular n D then
    additive (Score.combinations n D (pool (indicators enc f) (start xs r fx) m))
  else ∅

omit [Fintype C] [DecidableEq X] [DecidableEq Y] [NeZero n]
  [Module (ZMod n) X] [Module (ZMod n) Y] [Fintype X] [Fintype Y] in
theorem back (L : X →+ ZMod n) :
    (Cluster.act E (AddEquiv.refl (ZMod n)) L).comp E.toAddMonoidHom = L :=
  AddMonoidHom.ext fun x => Cluster.square E (AddEquiv.refl (ZMod n)) L x

include a
omit [Fintype C] [DecidableEq X] [DecidableEq Y] in
theorem diagonal_change :
    Cluster.Paired E (AddEquiv.refl (ZMod n)) (diagonals n D) (diagonals n D') := by
  intro L
  constructor
  · exact fun h => a.reverse.diag_mem h
  intro h
  exact back E L ▸ a.diag_mem h

include same in
theorem word_change (m : ℕ) :
    Cluster.Paired E (AddEquiv.refl (ZMod n)) (words enc f xs fx n D m)
      (words enc f' us fu n D' m) := by
  by_cases v : Regular n D
  · have u := (a.reg_iff (n := n)).mp v
    rw [words,words,dif_pos v,dif_pos u]
    have w := Reindex.matched enc f f' same a (start xs v fx) (start us u fu) m
    apply additive_move
    intro L
    constructor
    · exact fun h => w.reverse.functional a.reverse (φ := L) h
    intro h
    have j := w.functional a (φ := Cluster.act E (AddEquiv.refl _) L) h
    rwa [back] at j
  have b := mt (a.reg_iff (n := n)).mpr v
  rw [words,words,dif_neg v,dif_neg b]
  intro L
  simp

end QIso.Forecast

