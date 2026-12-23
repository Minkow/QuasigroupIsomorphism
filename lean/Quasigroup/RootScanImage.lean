import Quasigroup.RootScanMove
import Quasigroup.RootScanPerm

/-! Both directions of the executable permutation agree with a genuine split root and its inverse. No choice of matrix coordinates is needed at run time. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))
variable {u v : V (Fin n) K} {a b : D.V}
    (ha : M.e a = Trim.front C u) (hb : M.e b = Trim.front C v)

def build (τ : D.V → D.V) (a b : D.V) : Equiv.Perm D.V :=
  checkPerm D.table (push D B τ a b) (push D B τ a (-b))

noncomputable def mapRoot := (lift D M).comp (Trim.embed C)

include nz t ha hb
theorem image (f : Flat O.s u (O.s.σ c • v)) (z : D.V) :
    push D B (twist D B).get a b z = mapRoot D M O C f.aut z := by
  apply M.e.injective
  apply (Trim.coord C).injective
  rw [action D B M c O C nz t ha hb,mapRoot,MonoidHom.comp_apply,under,Trim.entry]
  rfl

theorem built (f : Flat O.s u v) :
    build D B (twist D B).get a b = mapRoot D M O C (f.right (O.s.σ c)).aut := by
  apply checked
  · exact image D B M c O C nz t ha hb (f.right _)
  intro z
  have m : M.e (-b) = Trim.front C (-v) := by rw [map_neg,hb,map_neg]
  have e := image D B M c O C nz t ha m (f.minus.right _) z
  rw [←map_inv,Flat.inv]
  exact e.trans (congrArg (fun g => mapRoot D M O C g z)
    (by simp only [smul_neg]))

end QIso.RootScan

