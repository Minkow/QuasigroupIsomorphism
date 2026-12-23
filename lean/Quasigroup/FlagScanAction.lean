import Quasigroup.FlagScanLayouts

/-! The stabilizer of a single block acts by evaluating its own coordinate. No permutation needs to be chosen while computing this map. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

namespace Local
variable (B : Layout p G V)

def applyAt (i : B.I) (g : B.stabilizer i) (v : B.U) :=
  B.coord (g.val • B.coord.symm (fun _ => v)) i

theorem coordinate (i : B.I) (g : B.stabilizer i) (x : V) :
    applyAt B i g (B.coord x i) = B.coord (g.val • x) i := by
  have r := Finest.carries B.coord B.maps g.val i
    (x := B.coord.symm fun _ => B.coord x i) (y := x) (by rw [B.coord.apply_symm_apply])
  rw [Finest.fixed] at r
  exact r

def active (i : B.I) : DistribMulAction (B.stabilizer i) B.U where
  smul := applyAt B i
  one_smul v := by
    obtain ⟨x,rfl⟩ := Finest.onto B.coord i v
    exact (coordinate B i 1 x).trans (by simp)
  mul_smul g h v := by
    obtain ⟨x,rfl⟩ := Finest.onto B.coord i v
    change applyAt B i (g*h) _ = applyAt B i g (applyAt B i h _)
    rw [coordinate,coordinate,coordinate,Subgroup.coe_mul,mul_smul]
  smul_zero g := by
    have e := coordinate B i g 0
    simpa only [map_zero,smul_zero,Pi.zero_apply] using e
  smul_add g v w := by
    obtain ⟨x,rfl⟩ := Finest.onto B.coord i v
    obtain ⟨y,rfl⟩ := Finest.onto B.coord i w
    change applyAt B i g _ = applyAt B i g _ + applyAt B i g _
    rw [←Pi.add_apply,←map_add,coordinate,coordinate,coordinate,smul_add,map_add,Pi.add_apply]

theorem active_eq (i : B.I) : active B i = localAction B.coord B.maps i := by
  apply DistribMulAction.ext
  funext g v
  obtain ⟨x,rfl⟩ := Finest.onto B.coord i v
  exact (coordinate B i g x).trans (local_eq B.coord B.maps i g x).symm

variable [Finite G]

def row (i : B.I) : Problem.{u,u,u} p :=
  letI := active B i
  Clifford.plain p (B.stabilizer i) B.U B.U

theorem row_eq (i : B.I) : row B i = B.row i := by rw [row,active_eq]; rfl

def read (i : B.I) : B.stabilizer i →* (row B i).Marginal := (row B i).singleMap

theorem onto (i : B.I) : Function.Surjective (read B i) :=
  (SmallSlot.action (row B i).G (row B i).X).rangeRestrict_surjective

end Local

end QIso.FlagScan

