import Quasigroup.LinearScanImage
import Quasigroup.RowScanGate

/-! A membership reader for the linear branch. It only compares cached scalar coordinates of explicit vectors and their images. -/
set_option autoImplicit false
namespace QIso.LinearScan
open Module CyclicField KeySpace FlagScan Trim
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type v} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

abbrev Passes (f : D.V → Tuple D) (g : G) :=
  ∀ x, (front (f x) = 0 → g • x = x) ∧ back (f (g • x)) = back (f x)

/- Pass the length explicitly so that deciding the equations at successive
   points cannot recompute the basis for every quantified coordinate. -/
@[noinline] def atRank (t : ℕ) (f : D.V → Fin t → D.V) (g : G) : Bool :=
  letI := D.table.dec
  letI := D.table.present
  decide (∀ x, (front (f x) = 0 → g • x = x) ∧ back (f (g • x)) = back (f x))

def test (f : D.V → Tuple D) (g : G) : Bool :=
  atRank D (dim D) f g

def build : RowScan.Gate G :=
  let L := KeySpace.index D
  let C := D.table.cache (Y := fun _ => Tuple D) (lookup D L)
  ⟨test D C.get⟩

theorem test_iff (f : D.V → Tuple D) (g : G) :
    test D f g = true ↔ Passes D f g := by
  letI := D.table.dec
  letI := D.table.present
  exact decide_eq_true_iff

theorem build_iff (g : G) : (build D).test g = true ↔ Passes D (coord D) g := by
  simp only [build,Deck.cache_eq,lookup_eq,test_iff]

theorem front_zero (x : D.V) : front (coord D x) = 0 ↔
    front ((basis D M).equivFun (M.e x)) = 0 := by
  rw [coord_eq D M]
  simp only [funext_iff,front,Function.comp_apply,Pi.zero_apply,map_eq_zero_iff _ M.injective]

theorem back_eq (x y : D.V) : back (coord D x) = back (coord D y) ↔
    back ((basis D M).equivFun (M.e x)) = back ((basis D M).equivFun (M.e y)) := by
  simp only [coord_eq D M,funext_iff,back,Function.comp_apply,M.injective.eq_iff]

end QIso.LinearScan

