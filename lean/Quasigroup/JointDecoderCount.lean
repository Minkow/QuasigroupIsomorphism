import Quasigroup.JointDecoder

/-! Lengths of the lists computed at the unresolved two-slot leaf, including three derived rounds, the independent-side test and the outer coset restriction. -/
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

namespace Decoder
variable (D : Decoder.{u,v,w} p m k c) {Q} (s : Q.Input) (f : Q.Fits m)
  (a : Q.Base k) (b : Q.flip.Base k) (d : D.Transport)

theorem model_size :
    letI := Q.xAction
    letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
    (D.model s f a b d).s.length ≤
      (2*Q.rounds + 2*Q.flip.rounds)*p^(c*m) := by
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  rw [add_mul]
  exact (Q.encounter_length s _ _ (d Q s f a b)).trans
    (Nat.add_le_add (D.side_size s f a) (D.side_size (Q := Q.flip) s f.flip b))

omit [Fact p.Prime] in
theorem price : p^(5*m)*p^(5*m)*(p^(c*m)*p^(c*m)) = p^((10+2*c)*m) := by
  rw [←pow_add,←pow_add,←pow_add]
  congr 1
  ring

theorem leaf (B : Track.{u,t} p m Q.G) (v : Q.M) :
    let W := D.panel s f a b d
    let L := p^((10+2*c)*m)
    (∀ g, Q.P.error g = v ↔ (W.solve B s v).val.denotes g) ∧
    (W.solve B s v).val.number ≤ Nat.log2 (Nat.card Q.G)+(L-1) ∧
    (W.cut B s).kernel.generators.length ≤ 6*p^(3*m) ∧
    (W.cut B s).restrict.reps.length ≤ L ∧
    (W.generators B s).val.length ≤ 2*s.val.length*L ∧
    (Q.jointTable s).length ≤ 2*m*p^(2*m) := by
  let W := D.panel s f a b d
  have e := price (p := p) (m := m) (c := c)
  obtain ⟨i,j,l⟩ := W.costs B s f
  have h : Q.a+Q.b ≤ 2*m := by have := f.1; have := f.2; omega
  refine ⟨(W.solve B s v).property,(W.output B s v).trans ?_,i,j.trans e.le,
    l.trans (Nat.mul_le_mul_left _ e.le),(Q.table_size s).trans
      (Nat.mul_le_mul h (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h))⟩
  rw [e]

end Decoder

end QIso.Tensor.Problem
