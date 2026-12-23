import Quasigroup.CyclicFieldSimple
import Quasigroup.CliffordReading

/-! The copy in a split natural realization is simple for the given group. An invariant additive subgroup would give a submodule for its integral operator ring. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
    {N : Subgroup Q.Marginal} (T : Realization N) (P : T.Split)
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 790000

local instance natural : DistribMulAction N T.E.U := DistribMulAction.compHom T.E.U T.E.act

include P in
theorem reference : Simple N T.E.U := by
  intro x nx U stable hx z
  let Y := U.map T.E.inc
  have h (g : N) (y : Q.X) (m : y ∈ Y) : Q.Marginal.subtype g.val y ∈ Y := by
    obtain ⟨u,hu,rfl⟩ := m
    exact ⟨g • u,stable g u hu,T.E.eqn g u⟩
  let B := invariant Q.Marginal.subtype N Y h
  have s : B ≤ T.E.inside := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have n : B ≠ ⊥ := by
    intro e
    have m : T.E.inc x ∈ B := ⟨x,hx,rfl⟩
    rw [e,Submodule.mem_bot] at m
    exact nx (T.E.inj (m.trans (map_zero _).symm))
  have r : B = T.E.inside :=
    s.eq_or_lt.resolve_right (fun t => n ((isSimpleModule_iff_isAtom.mp P.simple).2 _ t))
  have m : T.E.inc z ∈ B := by rw [r]; exact ⟨z,rfl⟩
  obtain ⟨y,u,k⟩ := (show T.E.inc z ∈ Y from m)
  exact T.E.inj k ▸ u
end QIso.CyclicField

