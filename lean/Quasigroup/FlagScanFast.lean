import Quasigroup.FlagScanVisible

/-! Replace the local functions by the pure-vector implementation. The marginal subgroups, onto proofs and recognition statements still use the original coordinates. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


namespace Visible
variable {B : Layout p G V} (E : Visible B) (i : B.I)

def applyBlock (g : B.stabilizer i) : AddAut B.U where
  toFun := E.move i g
  invFun := E.move i g⁻¹
  left_inv v := by
    letI := Local.active B i
    rw [E.agrees,E.agrees]
    exact inv_smul_smul g v
  right_inv v := by
    letI := Local.active B i
    rw [E.agrees,E.agrees]
    exact smul_inv_smul g v
  map_add' v w := by
    letI := Local.active B i
    rw [E.agrees,E.agrees,E.agrees]
    exact smul_add g v w

variable [Finite G]

theorem same (g : B.stabilizer i) : E.applyBlock i g = (Local.read B i g).val :=
  AddEquiv.ext (E.agrees i g)

def fast : B.stabilizer i →* (Local.row B i).Marginal where
  toFun g := ⟨E.applyBlock i g,by rw [E.same]; exact (Local.read B i g).property⟩
  map_one' := Subtype.ext (show E.applyBlock i 1 = 1 from by rw [E.same,map_one]; rfl)
  map_mul' g h := Subtype.ext (show E.applyBlock i (g*h) =
      E.applyBlock i g * E.applyBlock i h from by rw [E.same,E.same,E.same,map_mul]; rfl)

theorem fast_eq : E.fast i = Local.read B i :=
  MonoidHom.ext fun g => Subtype.ext (E.same i g)

end Visible
end QIso.FlagScan

