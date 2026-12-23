import Quasigroup.DetectorSolver
import Quasigroup.DetectorCost

/-! Three prescribed slots. Only small elementary quotients, the marker laws, generation and ordered commutation are required. The columns need no classification. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

variable {m : ℕ} [Finite G]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 9200

structure Table (p m : ℕ) [Fact p.Prime] (H : Subgroup G) (J : Type t) where
  U : Fin 3 → J → Subgroup G
  signs : Fin 3 → J → G
  mark : ∀ i j, Marker p H (U i j) (signs i j)
  covers : ∀ i, H ≤ iSup (U i)
  comm : ∀ i k, i < k → ∀ j l, ∀ x : U i l, signs k j * x.val = x.val * signs k j
  size : ∀ i j, Nat.card (Elementary.Quot p (U i j)) ≤ p^m
  pos : 0 < m

namespace Table
variable (b : Table p m H J)

def spaces : Fin 3 × J → Space.{u,u} p H := fun x => Elementary.space (b.mark x.1 x.2)

theorem fits : Fits b.spaces m :=
  ⟨b.pos,fun x => Elementary.cost _ (b.size x.1 x.2)⟩

def batch (i : Fin 3) : Batch b.spaces J where
  U := b.U i
  a := b.signs i
  mark := b.mark i
  covers := b.covers i
  axes := by
    rintro j f h ⟨x,t⟩
    exact ⟨(i,j),Elementary.column (b.mark i j),Elementary.detects (b.mark i j) f h t⟩

def passes (V : Type*) [AddCommGroup V] [DistribMulAction G V] :=
  ∀ a : Fin 3 → J, wordAct V (fun i => b.signs i (a i)) [0,1,2] = 0

variable [Finite V] [Module (ZMod p) V] (z : b.passes V)

include z in
theorem degree : Bound b.spaces 2 (⊤ : AddSubgroup V) := three b.batch b.comm z

def tensor : Mixed.TensorFlag p m H V (chain H V).length :=
  flag b.fits (b.degree z) (chain H V)

def solve {c : ℕ} (facts : Problem.ClassicalFacts.{u,u,u} c)
    (T : Problem.Track.{u,i} p m H) : Mixed.ImageSolver H V :=
  solution b.fits (b.degree z) facts T

end Table

end QIso.Detector

