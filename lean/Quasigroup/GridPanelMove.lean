import Quasigroup.GridPanelCoordinates

/-! After the common change of order, a single shear has support on exactly the designated pair. The coefficient is its image under the prime-field embedding. -/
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

abbrev axes (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :=
  (planeOrder e K).toMonoidHom.comp (pack K p h)

theorem key (b : Fin r) (t : Fin 3) {a c : Fin 2} (ne : a ≠ c) (x : ZMod p) :
    axes e h K p (place p r t (BlockTest.move (ZMod p)
      (show (a,b) ≠ (c,b) from fun u => ne (congrArg Prod.fst u)) x)) =
      BlockTest.move K ((positions e h b).injective.ne
        (show (t,a) ≠ (t,c) from fun u => ne (congrArg Prod.snd u)))
          (ZMod.castHom (dvd_refl p) K x) := by
  apply Subtype.ext
  ext i j
  change (planeOrder e K (pack K p h _)).val i j = _
  rw [packed,root]
  have v (d : Fin 2) (k : I) :
      put r (4*m-6*r) t (d,b) = order e h k ↔ positions e h b (t,d) = k :=
    (Equiv.symm_apply_eq (order e h)).symm
  simp only [BlockTest.move,transvection,Matrix.add_apply,Matrix.single,Matrix.of_apply,v,
    Matrix.one_apply,(order e h).injective.eq_iff]

end QIso.GridPanel

