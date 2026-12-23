import Quasigroup.PlotForecast
import Quasigroup.RestoreStrict

/-! On the actual graph charts the stronger verifier is exactly the conjunction of correct restrictions and coverage of the error set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {Z : Type v} (G : List (Chart s)) (p f : Cell s → Z)
open Restore

variable (v : ∀ g : Chart s, Cell g.domain → Z)

theorem sections : Sections (rows G v) := by
  intro k t
  obtain ⟨g,i,rfl⟩ := List.mem_map.mp t
  exact g.cancel

theorem faithful : Sound (rows G v) f ↔ Accurate G f v := by
  constructor
  · intro h g a
    have t : row g (v g) ∈ rows G v := List.mem_map.mpr ⟨g,a,rfl⟩
    exact funext (h _ t)
  exact check G f v

theorem validated [DecidableEq Z] (xs : List (Cell s)) (e : ∀ x, x ∈ xs) :
    strict (rows G v) p f xs = true ↔ Accurate G f v ∧ Near G p f := by
  rw [strict_iff _ _ _ xs e (sections G v),faithful,catches]

end QIso.Plot

