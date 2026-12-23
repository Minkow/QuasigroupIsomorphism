import Quasigroup.FailedProbe
import Quasigroup.OrbitRename

/-! Enumeration of all images of the smaller mark from target data.
Extensions of partial assignments may be arbitrary off the support. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Prefix Updates
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}

variable [Fintype X] [Fintype Y] {z : X} {t : X → X → Finset X}
    {z' : Y} {t' : Y → Y → Finset Y}

namespace Failure
variable (F : Failure A k b C s z t)

def assign (z' : Y) (p : ↥F.args → Y) (x : X) : Y :=
  if h : x ∈ F.args then p ⟨x,h⟩ else z'

def evaluate (B : Finset Y) (z' : Y) (t' : Y → Y → Finset Y) (p : ↥F.args → Y) :=
  ((F.D.rename B (F.assign z' p)).read k s F.round z' t').erase z'

def candidates (B : Finset Y) (z' : Y) (t' : Y → Y → Finset Y) :=
  univ.image (F.evaluate B z' t')

theorem exact_image {w : Marked A B} (a : w.Aligned z z' t t') (fit : b+3 ≤ s) :
    F.smaller.image w.e = F.evaluate B z' t' (fun x => w.e x.val) := by
  have ok : ∀ x ∈ F.D.support, F.assign z' (fun x => w.e x.val) x = w.e x :=
    fun x hx => dif_pos hx
  rw [smaller,image_erase w.e.injective,a.root,evaluate,F.D.same w _ ok,Recipe.images a fit]

theorem cover {w : Marked A B} (a : w.Aligned z z' t t') (fit : b+3 ≤ s) :
    F.smaller.image w.e ∈ F.candidates B z' t' := by
  rw [F.exact_image a fit]
  exact mem_image_of_mem _ (mem_univ _)

theorem count : (F.candidates B z' t').card ≤ Fintype.card Y ^ F.args.card := by
  unfold candidates
  exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fun,Fintype.card_coe])

end Failure
end QIso.Geometry.Probe
