import Quasigroup.TrackedWord

/-! A matrix tensor flag and a small permutation base now supply the mixed cocycle program. The count in this file is the outer mixed budget. Each tracked pair invocation has its own tensor count. -/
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

namespace TensorFlag
variable (L : TensorFlag p m C M n)

def trackedSeries : Series C M n :=
  ⟨L.F,L.stable,L.down,L.top,L.bot,fun j t =>
    letI := Section.layerAct (L.stable (j+1)) (L.stable j)
    (L.words j t).tracked E link T⟩

def trackedMatrix (killed : ∀ x : M, p • x = 0) : MatrixSolver.{u,v,w} C M :=
  (L.trackedSeries E link T).matrix killed T.tables

variable {D : Type r} [Group D] [Finite D] [IsSolvable D] [Finite M]
    [DistribMulAction D M] {N : ℕ} (h : Actions C D M p N)

def tracked : Program.{u,v,w,r} C D M N :=
  mixed h (L.trackedMatrix E link T h.killed)

variable {G : Type u} [Group G] [Finite G] [DistribMulAction G M]
    (x : Input G) (f : Maps G C D M) (P : Patch G M) (y : M)

theorem tracked_correct :
    let out := L.tracked E link T h G x f P y
    out.calls ≤ (width M)^11 * (1+((width M+1)*(width M+1))^10*N) ∧
      ∀ g, P.error g = y ↔ out.reply.val.denotes g :=
  complete h (L.trackedMatrix E link T h.killed) x f P y

end TensorFlag

end QIso.Mixed
