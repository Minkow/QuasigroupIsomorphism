import Quasigroup.EliminationKit
import Quasigroup.ProbeSpace

/-! The computed map to the ordered tuple of all test forms. A single
ambient action suffices for every target of the input cocycle. -/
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

def mapChart (k : Type*) [Field k] (X Y : Type*) [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k X] [FiniteDimensional k Y] :
    (X →ₗ[k] Y) ≃ₗ[k] (Fin (finrank k (X →ₗ[k] Y)) → k) :=
  (finBasis k (X →ₗ[k] Y)).equivFun

def probeChart (p : ℕ) [Fact p.Prime] (M V : Type*) [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) M] :
    (M →ₗ[ZMod p] Bil p V) ≃ₗ[ZMod p] (Fin (count p M V) → ZMod p) :=
  mapChart (ZMod p) M (Bil p V)

def blind (M : Type*) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] :
    AddSubgroup M :=
  letI := bilAct ρ
  invisible G p M (Bil p V)

def detectors (gen : groupOf S = ⊤) :
    letI := bilAct ρ
    Kit p G M (Bil p V) (count p M V) := by
  letI := bilAct ρ
  exact kit S (probeChart p M V) gen

variable (gen : groupOf S = ⊤)

def tests : M →+ Forms (ZMod p) V (Fin (count p M V)) :=
  letI := bilAct ρ
  (detectors (M := M) ρ S gen).map

theorem tests_equivariant (g : G) (x : M) :
    letI := Frame.act ρ (Fin (count p M V))
    tests ρ S gen (g • x) = g • tests ρ S gen x := by
  letI := bilAct ρ
  exact (detectors (M := M) ρ S gen).law g x

theorem tests_kernel : (tests (M := M) ρ S gen).ker = blind ρ M := by
  letI := bilAct ρ
  exact (detectors (M := M) ρ S gen).kernel

theorem tests_stable : InvariantUnder G (tests (M := M) ρ S gen).ker := by
  letI := bilAct ρ
  exact (detectors (M := M) ρ S gen).stable

end QIso.Congruence
