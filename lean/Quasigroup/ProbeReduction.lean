import Quasigroup.ProbePotential

/-! A description of the acting group together with a small-layer flag
on the intrinsic kernel determines every input to the form reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Congruence
open Gluing Gluing.Patch Pairing Module Elimination Short
universe u v w i t r α β γ κ μ ν
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {M : Type w} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  (ρ : G →* (End (ZMod p) V)ˣ) (S : List G)

variable {σ : Type t} {δ : Type r} {n b d t : ℕ}

theorem blind_stable (M : Type*) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] :
    InvariantUnder G (blind ρ M) := by
  letI := bilAct ρ
  intro g x m f h
  rw [h g x,show f x = 0 from m f h,smul_zero]

def transportTail {A B : AddSubgroup M} (eq : A = B) {h : InvariantUnder G A}
    (k : InvariantUnder G B) (T : Tail h n b t) : Tail k n b t := by
  subst B
  exact T

structure Presentation (G M : Type*) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] (V : Type v) [AddCommGroup V] [Module (ZMod p) V]
    (σ : Type t) (δ : Type r) (n b d t : ℕ) where
  frame : Frame (ZMod p) V σ δ
  ρ : G →* (End (ZMod p) V)ˣ
  faithful : Function.Injective ρ
  ambient : ∀ g, ρ g ∈ frame.group
  index : ρ.range.relIndex frame.group ≤ d
  model : Ordinary.Model.{α,v,_,β,γ,κ,μ,ν} ρ
  tail : Tail (blind_stable ρ M) n b t

namespace Presentation
variable (D : Presentation G M p V σ δ n b d t)
    [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) M]
    (gen : groupOf S = ⊤) (P : Patch G M)

def prepare :
    FormReduction P S (ZMod p) V (Fin (count p M V)) σ δ n b d t where
  frame := D.frame
  ρ := D.ρ
  faithful := D.faithful
  ambient := D.ambient
  index := D.index
  tests := tests D.ρ S gen
  potential := origin D.ρ S gen P
  equations := compatible D.ρ S gen P D.frame D.ambient D.model
  tail := transportTail (tests_kernel D.ρ S gen).symm (tests_stable D.ρ S gen) D.tail

theorem kernel : (D.prepare S gen P).tests.ker = blind D.ρ M :=
  tests_kernel D.ρ S gen

end Presentation

end QIso.Congruence
