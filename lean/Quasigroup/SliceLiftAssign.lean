import Quasigroup.SliceLiftWidth

/-! A map to the whole product. Repeated indices retain disjoint slots and irrelevant characteristics are set to the identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000
def slot (i : ι) (e : pn i = p) : Trio p (width a) →* W i := by
  letI : CharP (D i).K p := e ▸ (D i).char
  exact (D i).f.comp (pack (D i).K p (fit (D i) large))

def distribute (p : ℕ) [Fact p.Prime] : Trio p (width a) →* ∀ i, W i :=
  Pi.monoidHom (fun i => if e : pn i = p
    then (slot D large i e).comp (assigned idx i p (width a)) else 1)

theorem outside (x : Trio p (width a)) (i : ι) (e : pn i ≠ p) :
    distribute D large idx p x i = 1 := by
  simp [distribute,e]

theorem off (h : Fin (width a)) (j : Fin 3) (i : ι) (ne : idx j ≠ i) :
    distribute D large idx p (letters (ZMod p) p h j) i = 1 := by
  by_cases e : pn i = p
  · simp [distribute,e,assign_letter,ne]
  · exact outside D large idx _ i e

theorem on_axis (h : Fin (width a)) (j : Fin 3) (e : pn (idx j) = p) :
    distribute D large idx p (letters (ZMod p) p h j) (idx j) =
      slot D large (idx j) e (letters (ZMod p) p h j) := by
  simp [distribute,e,assign_letter]

end QIso.SliceLift

