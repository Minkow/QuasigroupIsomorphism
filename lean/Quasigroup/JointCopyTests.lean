import Quasigroup.JointMeetingSimple

/-! The two representation conditions are equivalent to finding a nonzero column in the solution of one of two explicitly bounded linear systems. -/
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

variable {Q} {q : ℕ} (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)
  (l : F.recoveredN) (r : H.recoveredN)
  (s : Q.Input) (a : Q.Base k) (b : Q.flip.Base k)

open CyclicScan

def naturalTest (s : Q.Input) :=
  letI := Q.fourthOnX
  letI := Q.fourthOnY
  nonzero p (Q.meetingInput s).gens Q.X Q.Y

def dualTest (s : Q.Input) :=
  letI := Q.fourthOnX
  letI := Q.fourthOnY
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  letI := contra (G := Q.meeting) p Q.X
  nonzero p (Q.meetingInput s).gens (Covector p Q.X) Q.Y

theorem testWidths :
    letI := Q.fourthOnX
    letI := Q.fourthOnY
    letI : Finite (Covector p Q.X) := finite_homs _ _
    letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
    letI := contra (G := Q.meeting) p Q.X
    (solutions p (Q.meetingInput s).gens Q.X Q.Y).length = Q.a*Q.b ∧
    (solutions p (Q.meetingInput s).gens (Covector p Q.X) Q.Y).length = Q.a*Q.b := by
  letI := Q.fourthOnX
  letI := Q.fourthOnY
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  letI := contra (G := Q.meeting) p Q.X
  have d : finrank (ZMod p) (Covector p Q.X) = Q.a :=
    (linearize p Q.X (ZMod p)).finrank_eq.trans Subspace.dual_finrank_eq
  rw [count_solutions,count_solutions,d]
  exact ⟨rfl,rfl⟩

include l r
omit r in
include H in
theorem free_iff : Q.isProduct s F = true ↔ Q.FreeSide := by
  rw [Q.isProduct_iff s F H]
  constructor
  · intro a x m
    obtain ⟨g,u,v⟩ := a (⟨x,(show Q.series 3 = F.R from l) ▸ m⟩ : F.R) 1
    exact ⟨g.val,congrArg Subtype.val u,congrArg Subtype.val v⟩
  intro a
  exact (F.independent_iff H Q.marginalPair).mpr
    (fun x _ => a _ ((show Q.series 3 = F.R from l).symm ▸ x.val.property))

theorem copyTests (pos : 0 < Q.a) (ix : ¬ Reducible (Q.preimage F.R) p Q.X)
    (iy : ¬ Reducible (Q.flip.preimage H.R) p Q.flip.X) :
    (naturalTest s = true ↔ Q.Copies) ∧ (dualTest s = true ↔ Q.Paired) := by
  letI := Q.fourthOnX
  letI := Q.fourthOnY
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  letI : Finite (Covector p Q.X) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p Q.X) := Module.Finite.of_finite
  letI := contra (G := Q.meeting) p Q.X
  letI : Nontrivial (Covector p Q.X) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [SmallIndex.characters]; exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance)
  have x := firstSimple F H l r ix
  have y := secondSimple F H l r iy
  exact ⟨CyclicScan.equivalent p _ (Q.meetingInput s).all x y,
    CyclicScan.equivalent p _ (Q.meetingInput s).all (x.dual p) y⟩

end QIso.Tensor.Problem
