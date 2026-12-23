import Quasigroup.ProbeTarget

/-! After computing all tests we solve the generator equations in the
full tuple of forms. No potential or coboundary witness is part of the input. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Congruence
open Gluing Gluing.Patch Pairing Module Elimination Short
universe u v w i t r
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {M : Type w} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  (ρ : G →* (End (ZMod p) V)ˣ) (S : List G)

variable [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) M]

variable (gen : groupOf S = ⊤) (P : Patch G M)
 {σ : Type t} {δ : Type r} (B : Frame (ZMod p) V σ δ)
 (amb : ∀ g, ρ g ∈ B.group) (D : Ordinary.Model ρ)

def tupleChart (k : Type*) [Field k] (X : Type*) [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (n : ℕ) :
    (Fin n → X) ≃ₗ[k] (Fin (finrank k (Fin n → X)) → k) :=
  (finBasis k (Fin n → X)).equivFun

def origin : Forms (ZMod p) V (Fin (count p M V)) :=
  letI := Frame.act ρ (Fin (count p M V))
  potential (tupleChart (ZMod p) (Bil p V) (count p M V)) P S (tests ρ S gen)

include D amb in
theorem compatible :
    letI := Frame.act ρ (Fin (count p M V))
    P.Equations S (tests ρ S gen) (origin ρ S gen P) := by
  letI := Frame.act ρ (Fin (count p M V))
  exact potential_ok (tupleChart (ZMod p) (Bil p V) (count p M V)) P S (tests ρ S gen)
    gen (tests_equivariant ρ S gen) (D.on_forms B amb)

end QIso.Congruence
