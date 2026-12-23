import Quasigroup.JointRecognizer

/-! The new recursion has no choice of a second test subgroup.
This theorem bounds recursive calls and gives exact solution-coset
semantics under the stated structural recognition inputs. -/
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

namespace Recognizer
variable (D : Recognizer.{u,v,w} p m k c) (same : D.Align) {Q}
  (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m)

theorem solve_correct (v : Q.M) :
    (D.solve s f same B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (D.solve s f same B v).reply.val.denotes g :=
  directRun_correct (D.finish same) B s f v

theorem leaf (a : Q.Base k) (b : Q.flip.Base k) (v : Q.M) :
    let T := D.panel s f a b same
    let L := p^((10+2*c)*m)
    (∀ g, Q.P.error g = v ↔ (T.solve B s v).val.denotes g) ∧
    (T.solve B s v).val.number ≤ Nat.log2 (Nat.card Q.G)+(L-1) ∧
    (T.cut B s).kernel.generators.length ≤ 6*p^(3*m) ∧
    (T.cut B s).restrict.reps.length ≤ L ∧
    (T.generators B s).val.length ≤ 2*s.val.length*L ∧
    (Q.jointTable s).length ≤ 2*m*p^(2*m) := by
  let T := D.panel s f a b same
  have cost : p^(5*m)*p^(5*m)*(p^(c*m)*p^(c*m)) = p^((10+2*c)*m) := by
    rw [←pow_add,←pow_add,←pow_add]
    congr 1
    ring
  obtain ⟨u,v',w⟩ := T.costs B s f
  have le : Q.a+Q.b ≤ 2*m := by have := f.1; have := f.2; omega
  refine ⟨(T.solve B s v).property,(T.output B s v).trans ?_,u,v'.trans cost.le,
    w.trans (Nat.mul_le_mul_left _ cost.le),(Q.table_size s).trans
      (Nat.mul_le_mul le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos le))⟩
  rw [cost]
end Recognizer

end QIso.Tensor.Problem
