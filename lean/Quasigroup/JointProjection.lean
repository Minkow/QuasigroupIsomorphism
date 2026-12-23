import Quasigroup.JointBaseTrack
import Quasigroup.MatrixImage
import Quasigroup.TargetLift

/-! One target base handles the initial projection and all matrix subgroups embedded in the tensor solver. There is no enumeration of the source group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p m : ℕ}

namespace Track
variable {C : Type w} [Group C] {G : Type u} [Group G] (B : Track.{w,t} p m C)

def pull (π : G →* C) (inj : Function.Injective π) : Track.{u,t} p m G where
  Ω := B.Ω
  act := MulAction.compHom B.Ω π
  U := B.U
  ok g _ h := inj ((B.ok _ (Subgroup.mem_top (π g)) h).trans (map_one π).symm)
  points := B.points
  length := B.length

def project (x : Mixed.Input G) (π : G →* C) : Mixed.Projection x π :=
  letI := Fintype.ofFinite B.Ω
  ⟨Sims.Target.lift π B.U x.member x.gens,Sims.Target.exact x.test π B.U B.ok x.gens⟩

def tables : Mixed.Tables.{u,w} C := fun _ _ _ x π => B.project x π

variable [Finite G] (x : Mixed.Input G) (π : G →* C)

theorem fiber_size : 2^(B.project x π).fiber.gens.length ≤ Nat.card π.rangeRestrict.ker := by
  letI := Fintype.ofFinite B.Ω
  rw [Mixed.Projection.length,← (B.project x π).kernel]
  exact Sims.Target.kernel_size x.test π B.U x.gens

theorem counts :
    letI := Fintype.ofFinite B.Ω
    letI := MulAction.compHom B.Ω π
    let D := Sims.Target.prepare x.member B.U x.gens
    Sims.Target.entries D ≤ p^m*p^m ∧
    Sims.Target.volume x.member B.U (select x.member x.gens) ≤
      p^m*(2*Nat.log2 (Nat.card G)*p^m) := by
  letI := Fintype.ofFinite B.Ω
  letI := MulAction.compHom B.Ω π
  have size : Fintype.card B.Ω ≤ p^m := by rw [←Nat.card_eq_fintype_card]; exact B.points
  exact ⟨(Sims.Target.stored x.member B.U _).trans (Nat.mul_le_mul B.length size),
    (Sims.Target.volume_le x.test B.U _ (Short.short x.test x.gens)).trans
      (Nat.mul_le_mul B.length (Nat.mul_le_mul_left _ size))⟩

end Track

end QIso.Tensor.Problem
