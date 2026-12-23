import Quasigroup.PaletteArray

/-! The two tables to inspect are the original scalar table and one ordered array of scalar colors. Passing the unary scans gives both cardinality bounds used by the prediction step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v}
  {K r W l d : ℕ}
open Fourier Predictor Forecast
variable {T n : ℕ}

def panel (f : Cell s → Y) (r : ℕ) (x : Cell (layout s r)) :=
  observe f (grid s r x)

theorem arrays_equal (f : Cell s → Y) :
    observed (panel f r) = univ.image (observe (I := Fin r) f) :=
  (same_image (grid s r) (panel f r) (observe (I := Fin r) f) (fun _ => rfl)).symm

theorem panel_change (e : Move s t) (f : Cell s → Y) (g : Cell t → Y)
    (h : ∀ x, g (e.act x) = f x) (r : ℕ) (x : Cell (layout s r)) :
    panel g r ((gridMove e r).act x) = panel f r x := by
  funext i
  simp only [panel,observe,grid_move,cell,Function.comp_apply,← map_add,h]

theorem price_mono (a : r ≤ n) : colorBits W r ≤ colorBits W n := by
  unfold colorBits
  gcongr

theorem original [DecidableEq Y] (a : 0 < W) {f : Cell s → Y} (v : Passed W 1 f) :
    (observed f).card ≤ 2^colorBits W s.length :=
  count a f v

theorem panel_bound (a : 0 < W) (v : s.length ≤ T) {f : Cell s → Y}
    (ok : Passed W 1 (panel f r)) :
    (univ.image (observe (I := Fin r) f)).card ≤ 2^colorBits W (3*T*r) := by
  rw [← arrays_equal]
  have u := original (f := panel f r) (s := layout s r) a ok
  rw [length_layout] at u
  exact u.trans (Nat.pow_le_pow_right (by decide)
    (price_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v))))

def Cleared (W d : ℕ) (f : Cell s → Y) :=
  Passed W 1 f ∧ Passed W 1 (panel f (sideLen d))

theorem cleared (h : Window T d) (a : 0 < W) (b : W ≤ T)
    (v : s.length ≤ T) {f : Cell s → Y} (ok : Cleared W d f) :
    (observed f).card ≤ 2^budget d ∧
    (univ.image (observe (I := Fin (sideLen d)) f)).card ≤ 2^colorBits W (3*T*sideLen d) :=
  ⟨(original a ok.1).trans (Nat.pow_le_pow_right (by decide)
    (Forecast.count_colors h b v)),panel_bound a v ok.2⟩

end QIso.Palette

