import Quasigroup.AxisStepsMixed
import Quasigroup.JointProjection

/-! A base for the original group suffices for every subsequent projection to a subgroup. The lifting table depends on generators and the base, not the order of the target. -/
noncomputable section
set_option autoImplicit false
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

variable {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U)
set_option synthInstance.maxHeartbeats 157000
def tables : Mixed.Tables.{u,u} G := fun _ _ _ x π =>
  letI := Fintype.ofFinite Y
  ⟨Sims.Target.lift π U x.member x.gens,Sims.Target.exact x.test π U base x.gens⟩

variable {J : Type u} [Group J] [Finite J] (x : Input J) (π : J →* G)

theorem target_count :
    letI := Fintype.ofFinite Y
    letI := MulAction.compHom Y π
    let D := Sims.Target.prepare x.member U x.gens
    Sims.Target.entries D ≤ U.length*Nat.card Y ∧
    Sims.Target.volume x.member U (select x.member x.gens) ≤
      U.length*(2*Nat.log2 (Nat.card J)*Nat.card Y) := by
  letI := Fintype.ofFinite Y
  letI := MulAction.compHom Y π
  rw [Nat.card_eq_fintype_card]
  exact ⟨Sims.Target.stored x.member U _,Sims.Target.volume_le x.test U _ (Short.short x.test x.gens)⟩

def fromImage [Fact p.Prime] (t : ∀ x : V, p • x = 0) (h : ImageSolver G V) :
    MatrixSolver.{u,v,u} G V :=
  byImage t (tables base) h

end QIso.AxisSteps

