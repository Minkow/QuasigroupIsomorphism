import Quasigroup.AxisLetterSlots

/-! Assign possibly repeated component labels. Distinct labels commute by the product structure, equal labels by the three planted blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000


open Matrix AxisFrame AxisPlace
variable {n : ℕ} (v : Fin 2 ↪ Fin n) (many : ∀ j, 3*n ≤ 4*(D j).m)

variable (T : ∀ j (e : pn j = p), Three D large v j e)
    (hit : ∀ i, pn (idx i) = p)

def entryAt (j : ι) (e : pn j = p) (i : Fin 3) : Model p n →* ∀ k, W k :=
  (MonoidHom.mulSingle W j).comp ((T j e).F i)

theorem assigned_comm {i k : Fin 3} (ne : i ≠ k) {j t : ι}
    (e : pn j = p) (a : pn t = p) (x y : Model p n) :
    Commute (entryAt D large v T j e i x) (entryAt D large v T t a k y) := by
  by_cases h : j = t
  · subst t
    exact ((T j e).commute i k ne x y).map (MonoidHom.mulSingle W j)
  exact Pi.mulSingle_commute h _ _

def lane (i : Fin 3) := entryAt D large v T (idx i) (hit i) i

theorem separate (i j : Fin 3) (e : i ≠ j) (x y : Model p n) :
    Commute (lane D large idx v T hit i x) (lane D large idx v T hit j y) :=
  assigned_comm D large v T e _ _ _ _

theorem at_site (i : Fin 3) :
    lane D large idx v T hit i ((coord (ZMod p) v).push (turn (ZMod p) p)) =
    distribute D large idx p (letter p a i) := by
  funext j
  by_cases e : idx i = j
  · subst j
    rw [on_axis D large idx (first a) i (hit i)]
    exact (Pi.mulSingle_eq_same _ _).trans ((T _ (hit i)).exact_letter i)
  rw [SliceLift.off D large idx (first a) i j e]
  exact Pi.mulSingle_eq_of_ne (Ne.symm e) _

end QIso.AxisLetter

