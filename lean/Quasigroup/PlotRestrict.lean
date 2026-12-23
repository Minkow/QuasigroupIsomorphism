import Quasigroup.PlotSparse
import Quasigroup.RestoreUnordered
import Quasigroup.RestoreCheck

/-! Keep every restriction of the original table. Repeated substitutions and joint storage are allowed as long as the decoded restrictions agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {Z : Type v} (G : List (Chart s)) (p f : Cell s → Z)
open Restore

def restrict (g : Chart s) : Cell g.domain → Z := f ∘ g.write

def row (g : Chart s) (h : Cell g.domain → Z) : Entry (Cell s) Z :=
  ⟨Cell g.domain,g.read,g.write,h⟩

def rows (v : ∀ g : Chart s, Cell g.domain → Z) :=
  G.map fun g => row g (v g)

variable (v : ∀ g : Chart s, Cell g.domain → Z)
def Accurate := ∀ g ∈ G, v g = restrict f g
def Near := ∀ x, p x ≠ f x → ∃ g ∈ G, g.hit x

theorem check (a : Accurate G f v) : Sound (rows G v) f := by
  intro k t
  obtain ⟨g,i,rfl⟩ := List.mem_map.mp t
  exact fun y => congrFun (a g i) y

theorem catches : Catches (rows G v) p f ↔ Near G p f := by
  constructor
  · intro h x t
    obtain ⟨k,b,c⟩ := h x t
    obtain ⟨g,i,rfl⟩ := List.mem_map.mp b
    exact ⟨g,i,c⟩
  intro h x t
  obtain ⟨g,b,c⟩ := h x t
  exact ⟨_,List.mem_map.mpr ⟨g,b,rfl⟩,c⟩

theorem reconstruct (a : Accurate G f v) : run (rows G v) p = f ↔ Near G p f :=
  (exact_iff _ _ _ (check G f v a)).trans (catches _ _ _ _)

theorem original (h : Near G p f) : run (rows G (restrict f)) p = f :=
  (reconstruct G p f _ (fun _ _ => rfl)).mpr h

theorem from_error (P : Plan s) (h : P.Covers (fun x => p x ≠ f x)) :
    run (rows P.names (restrict f)) p = f := original _ _ _ h

end QIso.Plot

