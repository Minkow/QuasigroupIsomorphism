import Quasigroup.JointDecoder
import Quasigroup.JointProjection
import Quasigroup.MatrixFlag

/-! Apply the single-scan recursion to both slots pulled back along the same embedding. Faithfulness comes from the matrix group, including after tensor subquotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor Module
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {p m k c n : ℕ} [Fact p.Prime]
  (E : Problem.Decoder.{w,v,v} p m k c) (link : E.Transport)
  (T : Problem.Track.{w,t} p m C)

namespace Embedded
variable {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B] [FiniteDimensional (ZMod p) A]
    [FiniteDimensional (ZMod p) B] [DistribMulAction C A] [DistribMulAction C B]
    (ha : finrank (ZMod p) A ≤ m) (hb : finrank (ZMod p) B ≤ m)

def trackedRun [Finite J] (x : Input J) (π : J →* C) (inj : Function.Injective π)
    (R : Within π (A ⊗[ZMod p] B) Y) (P : Patch J Y) (w : Y) :
    P.Counted w ((max 1 m)^2*p^(8*m)) :=
  let Q := tensorProblem π R P
  (E.solve (Q := Q) ⟨x.gens,x.all⟩ ⟨ha,hb⟩ link (T.pull π inj) w).widen
    (Direct.cap (Fact.out : p.Prime).two_le ha hb)

def tracked : Embedded C (A ⊗[ZMod p] B) :=
  fun _ _ _ x π inj _ _ _ _ R P w => (trackedRun E link T ha hb x π inj R P w).reply

end Embedded

def Word.tracked (z : Word p m C M) : Embedded C M := by
  cases z with
  | short size => exact Embedded.small size
  | pair A B a b R => exact (Embedded.tracked E link T a b).down R

def WordSum.trackedSeries (z : WordSum p m C M) : Series C (∀ i, z.space i) z.count :=
  Coordinates.plan z.space fun i => (z.word i).tracked E link T

def WordSum.tracked (z : WordSum p m C M) : Embedded C M :=
  (z.trackedSeries E link T).embedded.down z.relation

end QIso.Mixed
