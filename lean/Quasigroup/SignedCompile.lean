import Quasigroup.SignedEnvelope

/-! Compile the cohomology calculation and the short flag into the
existing transporter with concrete generator equations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing Gluing Gluing.Patch Tensor
attribute [local instance] diagonal
universe u v w t l r m i j
variable {G : Type w} [Group G] {X : Type t} [AddCommGroup X]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [DistribMulAction G X]
    {δ : Type i} {d b n c : ℕ}

open Elimination Short
variable {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  [FiniteDimensional (ZMod p) X] [FiniteDimensional (ZMod p) M]

namespace Envelope
variable (D : Envelope p G X δ d)
    (T : Tail (blind_stable (action p G X) M) n b c)
    (S : List G) (gen : groupOf S = ⊤) (P : Patch G M)

include D in
theorem equations :
    letI := Congruence.Frame.act (action p G X) (Fin (count p M X))
    P.Equations S (tests (action p G X) S gen) (origin (action p G X) S gen P) := by
  letI := Congruence.Frame.act (action p G X) (Fin (count p M X))
  exact potential_ok (tupleChart (ZMod p) (Bil p X) (count p M X)) P S
    (tests (action p G X) S gen) gen (tests_equivariant (action p G X) S gen) (D.forms _)

def prepare : FormReduction P S (ZMod p) X (Fin (count p M X)) (Fin 0) δ n b d c where
  frame := D.frame
  ρ := action p G X
  faithful := D.inj
  ambient := D.contains
  index := D.price
  tests := tests (action p G X) S gen
  potential := origin (action p G X) S gen P
  equations := D.equations S gen P
  tail := transportTail (tests_kernel (action p G X) S gen).symm
    (tests_stable (action p G X) S gen) T

theorem kernel : (D.prepare T S gen P).tests.ker = blind (action p G X) M :=
  tests_kernel (action p G X) S gen

end Envelope

end QIso.Signed
