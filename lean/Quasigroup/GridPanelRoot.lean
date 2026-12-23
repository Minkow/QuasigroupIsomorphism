import Quasigroup.SliceLiftPack
import Quasigroup.HyperbolicPlaneSystem

/-! A prime-field elementary transvection in one slot, read in the packed block matrix over the actual field. -/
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

def put (r l : ℕ) (t : Fin 3) : (Fin 2 × Fin r) ↪ Layout r l where
  toFun a := .inl (a,t)
  inj' _ _ h := congrArg Prod.fst (Sum.inl.inj h)

abbrev place (p r : ℕ) [Fact p.Prime] (t : Fin 3) :=
  MonoidHom.mulSingle (fun _ : Fin 3 => SL (ZMod p) (Fin r)) t

theorem root (K : Type u) [Field K] [CharP K p] (t : Fin 3) {a b : Fin 2 × Fin r}
    (ab : a ≠ b) (x : ZMod p) :
    grid K p r l (place p r t (BlockTest.move (ZMod p) ab x)) =
      BlockTest.move K ((put r l t).injective.ne ab) (ZMod.castHom (dvd_refl p) K x) := by
  apply Subtype.ext
  ext i j
  rcases i with ⟨i,c⟩|i <;> rcases j with ⟨j,d⟩|j
  · by_cases q : c = d
    · subst d
      rw [entry]
      by_cases ct : c = t
      · subst c
        simp [place,put,BlockTest.move,transvection,Matrix.single,Matrix.one_apply]
        split <;> split <;> simp
      simp [place,put,BlockTest.move,transvection,Matrix.single,Matrix.one_apply,
        Ne.symm ct,apply_ite]
    simp [SliceLift.grid,put,BlockTest.move,transvection,Matrix.single,
      blockDiagonal_apply_ne _ _ _ q,q]
    grind
  · simp [SliceLift.grid,put,BlockTest.move,transvection,Matrix.single]
  · simp [SliceLift.grid,put,BlockTest.move,transvection,Matrix.single]
  · simp [SliceLift.grid,put,BlockTest.move,transvection,Matrix.single,Matrix.one_apply]

end QIso.GridPanel

