import Quasigroup.JointDisplay
import Quasigroup.JointStageCount
import Quasigroup.JointTrackedKernel

/-! The subgroup chart can now discard pointwise fixed rows on
both slots. The kernel list, active section and two flags are constructed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

structure Panel (m L : ℕ) where
  H : Subgroup Q.Joint
  price : H.index ≤ L
  test : Q.Joint → Bool
  law : ∀ g, test g = true ↔ g ∈ H
  coordinates : (Q.within H).Display m

namespace Panel
variable {Q} (A : Q.Panel m L) (B : Track.{u,t} p m Q.G) (s : Q.Input)

def cut : Q.Cut s L := ⟨tracked B s,A.H,A.price,A.test,A.law⟩

def generators : (Q.within A.H).Input :=
  ⟨(A.cut B s).restrict.generators,(A.cut B s).restrict.generates⟩

def solve (v : Q.M) : Q.P.Solution v :=
  (A.cut B s).solve ((Q.within A.H).displaySolve A.coordinates (A.generators B s)) v

theorem output (v : Q.M) :
    (A.solve B s v).val.number ≤ Nat.log2 (Nat.card Q.G) + (L-1) := by
  have e := (A.cut B s).output ((Q.within A.H).displaySolve A.coordinates
    (A.generators B s)) v (b := 0) (fun w =>
      (Q.within A.H).display_count _ _ w)
  rw [zero_add] at e
  exact e

theorem costs (f : Q.Fits m) :
    (A.cut B s).kernel.generators.length ≤ 6*p^(3*m) ∧
    (A.cut B s).restrict.reps.length ≤ L ∧
    (A.generators B s).val.length ≤ 2*s.val.length*L :=
  ⟨tracked_size B s f,(A.cut B s).counts⟩

end Panel

end QIso.Tensor.Problem
