import Quasigroup.JointConstituentFormCase
import Quasigroup.JointConstituentDeleted

/-! The external one-slot statement is only about primitive irreducible prime-field modules. One embedded constituent with its natural action suffices even when the tensor multiplicity and field degree are unspecified. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

def Primitive (Q : Problem.{u,v,w} p) :=
  ∀ (I U : Type v) [Fintype I] [Nontrivial I] [AddCommGroup U]
    [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] [Nontrivial U]
    (b : Q.X ≃ₗ[ZMod p] (I → U)), ¬ Permutes b (⊤ : Subgroup Q.G)

def PrimitiveLaw (p c : ℕ) [Fact p.Prime] : Prop :=
  ∀ Q : Problem.{u,v,w} p, 0 < Q.a → Q.Irreducible → Primitive Q → p^(c*Q.a) < Q.imageSize →
    ∃ A : Q.Anchor, Constituent A.R

variable (high : 40*m ≤ k) (f : Q.Fits m) (a : Q.Base k)

include high f a in
theorem natural (A : Q.Anchor) (d : Constituent A.R) : LinearType A.R ∨ FormType A.R := by
  obtain ⟨U,d,m,l,ρ,i,n,t,w⟩ := d
  have s := A.simple_action a f (by omega)
  obtain ⟨e,u⟩ := entire s ρ i n t
  rcases w with h|h|h
  · exact Or.inl (h.transport ρ e u)
  · have b := (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans_lt
      (A.exceeds a f (by omega))
    exact Or.inr ((h.transport ρ e u).form a.pos s b)
  exact (h.transport ρ e u A rfl (A.ready a f (by omega)).nonDeleted).elim

variable (law : PrimitiveLaw.{u,v,w} p c)

include high law in
theorem to_classical (cut : c*m ≤ k) : ClassicalLaw.{u,v,w} p m k := by
  intro W t b
  have e : p^(c*W.a) < W.imageSize :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      ((Nat.mul_le_mul_left c t.1).trans cut)).trans_lt b.big
  obtain ⟨A,d⟩ := law W b.pos b.irr (fun _ _ _ _ _ _ _ _ x => b.primitive x) e
  exact ⟨A,natural high t b A d⟩

end NaturalAction

end QIso.Tensor.Problem
