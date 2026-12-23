import Quasigroup.DetectorFlag
import Quasigroup.ClassicalFlag

/-! One two-factor query per actual section of the ambient composition flag. The decoder still assumes the primitive and projective representation theorems. -/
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

open Mixed
variable {c : ℕ} (facts : Problem.ClassicalFacts.{u,v,v} c)
    (T : Problem.Track.{u,t} p m H)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 9300

def series : Mixed.Series H V C.length :=
  ⟨C.F,C.stable,C.down,C.top,C.bot,fun r k =>
    letI := Section.layerAct (C.stable (r+1)) (C.stable r)
    (factorWord sz two C r k).tracked (facts.decoder p m).decoder
      ((facts.decoder p m).links facts.two) T⟩

def solution : Mixed.ImageSolver H V :=
  (series sz two (chain H V) facts T).embedded.image

def reference [Finite H] : Mixed.ImageSolver H V :=
  let pick := Problem.firstOnly.{u,v,v} p m (20*m)
  ((flag sz two (chain H V)).series pick (Problem.fallback pick)).embedded.image

def three_solution {G : Type u} [Group G] {H : Subgroup G}
    {N : I → Space.{u,v} p H} (sz : Fits N m)
    (T : Problem.Track.{u,t} p m H)
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] [Finite V] [Module (ZMod p) V]
    {J : Type w} (b : Fin 3 → Batch N J)
    (h : ∀ i j, i < j → (b j).precedes (b i)) (z : tests V b) : Mixed.ImageSolver H V :=
  solution sz (three b h z) facts T

end QIso.Detector

