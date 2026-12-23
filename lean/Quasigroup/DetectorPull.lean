import Quasigroup.DetectorTransport

/-! Solve on a different source group carrying the same action through a possibly noninjective map. The permutation track stays on the source. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,v} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

variable [Finite V] (sz : Fits N m) (two : Bound N 2 (⊤ : AddSubgroup V))
    (C : Chain H (⊤ : AddSubgroup V)) 

variable {K : Type w} [Group K] (π : K →* H)
set_option synthInstance.maxHeartbeats 143000
set_option synthInstance.maxSize 9000

def wordBack (r : ℕ) (k : r < C.length) :
    letI := DistribMulAction.compHom V π
    letI := Section.layerAct (back π _ (C.stable (r+1))) (back π _ (C.stable r))
    Mixed.Word p m K (Section.Layer (C.F (r+1)) (C.F r)) := by
  letI := DistribMulAction.compHom V π
  letI := Section.layerAct (C.stable (r+1)) (C.stable r)
  rw [layer_pull]
  exact pull (p := p) (m := m) (X := Section.Layer (C.F (r+1)) (C.F r)) π (factorWord sz two C r k)

def flagBack :
    letI := DistribMulAction.compHom V π
    Mixed.TensorFlag p m K V C.length :=
  letI := DistribMulAction.compHom V π
  ⟨C.F,fun r => back π _ (C.stable r),C.down,C.top,C.bot,fun r k =>
    letI := Section.layerAct (back π _ (C.stable (r+1))) (back π _ (C.stable r))
    one (wordBack sz two C π r k)⟩

def pullSolve [a : DistribMulAction K V] (e : ∀ (g : K) (x : V), g • x = π g • x)
    {c : ℕ} (facts : Problem.ClassicalFacts.{w,v,v} c)
    (T : Problem.Track.{w,t} p m K) : Mixed.ImageSolver K V := by
  have eq : a = DistribMulAction.compHom V π :=
    DistribMulAction.ext (funext fun g => funext (e g))
  rw [eq]
  letI := DistribMulAction.compHom V π
  exact ((flagBack sz two (chain H V) π).trackedSeries (facts.decoder p m).decoder
    ((facts.decoder p m).links facts.two) T).embedded.image

end QIso.Detector

