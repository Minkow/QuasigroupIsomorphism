import Quasigroup.PointCodeFunded
import Quasigroup.AxisLiftCache

/-! The source tables define the joint subgroup by an explicit membership predicate. The existence witness is eliminated only in proofs of the group laws and the two size bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

namespace FundedBy

variable (h : FundedBy H d n c ε)

def model : Cover H (space l).T where
  joint := {
    carrier := {z | (read d z.1.val).test (evaluate l z.2)}
    one_mem' := by
      obtain ⟨D,_,_,q⟩ := h
      exact (q 1 1).mp D.joint.one_mem
    mul_mem' := by
      obtain ⟨D,_,_,q⟩ := h
      rintro ⟨g,t⟩ ⟨k,z⟩ a b
      exact (q (g*k) (t*z)).mp (D.joint.mul_mem ((q g t).mpr a) ((q k z).mpr b))
    inv_mem' := by
      obtain ⟨D,_,_,q⟩ := h
      rintro ⟨g,t⟩ a
      exact (q g⁻¹ t⁻¹).mp (D.joint.inv_mem ((q g t).mpr a))
  }
  full := by
    intro g
    obtain ⟨D,_,_,q⟩ := h
    obtain ⟨x,m⟩ := D.full g
    exact ⟨x,(q g x).mp m⟩

theorem same (D : Cover H (space l).T)
    (q : ∀ (g : H) t, (g,t) ∈ D.joint ↔ (read d g.val).test (evaluate l t)) :
    D = h.model := by
  have e : D.joint = h.model.joint := by
    ext y
    exact q y.1 y.2
  cases D
  generalize h.model = U at *
  cases U
  congr 1

theorem numbers :
    bits h.model.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n ∧
    xi h.model.matrices.ker ≤ KnownBoard.allowance n c ε := by
  obtain ⟨D,r,m,q⟩ := id h
  rw [← h.same D q]
  exact ⟨r,m⟩

def prepare (V : List α) (ok : Sims.Base (⊤ : Subgroup H) V)
    (S : List H) (gen : groupOf S = ⊤) (w : Window n c ε)
    (law : Laws.{u} c) (space : Carry.volume l ≤ 2*Real.logb 2 n) :
    Prepared H l n c ε :=
  AxisLift.supply l V ok S gen h.model h.numbers.1 h.numbers.2 (fun g => read d g.val)
    (fun _ _ => Iff.rfl) w law space

end FundedBy

end QIso.PointCode

