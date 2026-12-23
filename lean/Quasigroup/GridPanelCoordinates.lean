import Quasigroup.GridPanelRoot
import Quasigroup.SignedPanelTable

/-! Record the precise permutation of coordinates through the packing, regrouping and change to the Levi order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r l : ℕ} [Fact p.Prime] [CharP K p]
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8000

open Hyperbolic SignedPanel
variable (e : I ≃ Fin 2 × PairIndex (Fin m)) (h : 6*r ≤ 4*m)

def flatten (h : 6*r ≤ 4*m) : Layout r (4*m-6*r) ≃ Sigma (Planes.PlanarSL.J (Fin m)) :=
  Fintype.equivOfCardEq (by
    rw [layout h,Fintype.card_sigma]
    simp [Planes.PlanarSL.J,Four,Nat.mul_comm])

def order (e : I ≃ Fin 2 × PairIndex (Fin m)) (h : 6*r ≤ 4*m) :
    I ≃ Layout r (4*m-6*r) :=
  (e.trans (groupBy (Fin m)).symm).trans (flatten h).symm

omit [DecidableEq I] [Fintype I] in
def positions (b : Fin r) : Locations ↪ I where
  toFun a := (order e h).symm (put r (4*m-6*r) a.1 (a.2,b))
  inj' := by
    rintro ⟨a,i⟩ ⟨c,j⟩ q
    have d := Sum.inl.inj ((order e h).symm.injective q)
    exact Prod.ext (congrArg Prod.snd d) (congrArg (fun v => v.1.1) d)

theorem packed (x : Trio p r) (i j : I) :
    (planeOrder e K (pack K p h x)).val i j =
      (SliceLift.grid K p r (4*m-6*r) x).val (order e h i) (order e h j) := rfl

end QIso.GridPanel

