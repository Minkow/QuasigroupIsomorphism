import Quasigroup.SignedSingleProgram
import Quasigroup.SignedDoubleProgram

/-! A recognition interface with no reference to the subquotient, cocycle,
target, marker positions, detecting maps, congruence tests or solutions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor Module Gluing
attribute [local instance] Tensor.diagonal
universe u v w r l i j t
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
  {G : Type u} [Group G] {X : Type w} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type r} [AddCommGroup Y] [DistribMulAction G Y]
  {M : Type t} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]

inductive Source (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (X : Type w) [AddCommGroup X] [DistribMulAction G X]
    (Y : Type r) [AddCommGroup Y] [DistribMulAction G Y] (m : ℕ) where
  | single {I K : Type v} [Fintype I] [DecidableEq I] [Field K] [Finite K]
      [Module (ZMod p) K] [CharP K p] [DistribMulAction G (V I K)]
      {s : Shape K} {F : Component s I G} {form : Bool}
      (h : HasRoots F form Set.univ) (top : F.D = ⊤)
      (half : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g)
      (size : 15 ≤ Fintype.card I) (bound : halfRank p I K ≤ m)
      (q : Onto G (V I K) X) (r : Onto G (V I K) Y)
  | joint {I K I' K' : Type v} [Fintype I] [DecidableEq I] [Field K] [Finite K]
      [Module (ZMod p) K] [CharP K p] [DistribMulAction G (V I K)]
      [Fintype I'] [DecidableEq I'] [Field K'] [Finite K']
      [Module (ZMod p) K'] [CharP K' p] [DistribMulAction G (V I' K')]
      {s : Shape K} {F : Component s I G} {form : Bool}
      {s' : Shape K'} {F' : Component s' I' G} {form' : Bool}
      (h : HasRoots F form Set.univ) (h' : HasRoots F' form' Set.univ)
      (a : Silent F (V I' K')) (b : Silent F' (V I K)) (top : F.D ⊔ F'.D = ⊤)
      (half : form = false → ∀ g ∈ F.D, ∀ d, Preserves K I d g)
      (half' : form' = false → ∀ g ∈ F'.D, ∀ d, Preserves K' I' d g)
      (size : 15 ≤ Fintype.card I) (size' : 15 ≤ Fintype.card I')
      (bound : halfRank p I K ≤ m) (bound' : halfRank p I' K' ≤ m)
      (q : Onto G (V I K) X) (r : Onto G (V I' K') Y)

variable [Finite G] [Finite M] [Module (ZMod p) X] [Module (ZMod p) Y]

def Source.program (J : Source.{u,v,w,r} p G X Y m) (R : Section G (X ⊗[ZMod p] Y) M)
    (dim : finrank (ZMod p) M ≤ n) : Program.{v} p G M n (8*m) (limit p m) := by
  cases J with
  | single h top half size bound q r => exact h.program_one top half size bound R q r dim
  | joint h h' a b top f f' e e' c c' q r =>
    exact h.program_two h' a b top f f' e e' c c' R q r dim

end QIso.Signed
