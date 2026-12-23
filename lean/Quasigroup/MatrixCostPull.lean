import Quasigroup.MatrixCostImage
import Quasigroup.DetectorPull

/-! The detector supplies exactly one word on each strict factor. Its pullback along the actual homomorphism preserves the count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Detector Mixed Gluing Tensor AxisSteps
universe u v w t j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {p m : ℕ} [Fact p.Prime] {I : Type j} {N : I → Detector.Space.{u,v} p H}
    [Finite V] (sz : Detector.Fits N m) (two : Detector.Bound N 2 (⊤ : AddSubgroup V))
    {K : Type w} [Group K] (π : K →* H)
set_option maxHeartbeats 2040000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 9000

def pulled [a : DistribMulAction K V] (e : ∀ (g : K) (x : V), g • x = π g • x)
    {c : ℕ} (facts : Problem.ClassicalFacts.{w,v,v} c)
    (T : Problem.Track.{w,t} p m K) :
    Images (pullSolve sz two π e facts T) (width V * quota p m) := by
  have eq : a = DistribMulAction.compHom V π :=
    DistribMulAction.ext (funext fun g => funext (e g))
  subst a
  letI := DistribMulAction.compHom V π
  let C := chain H V
  have length : C.length ≤ width V := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    simpa only [AddSubgroup.card_top] using C.height
  let f := flagBack sz two C π
  let y := flag (facts.decoder p m).decoder ((facts.decoder p m).links facts.two) T f
    (a := 1) (fun _ _ => le_rfl)
  exact (y.widen (by rw [one_mul]; exact Nat.mul_le_mul_right _ length)).image

end QIso.MatrixCost

