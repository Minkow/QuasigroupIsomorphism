import Quasigroup.PreparedTensor

/-! The terminal equation is solved from geometric input. The
remaining hypotheses of the recursion now request this input on
the simultaneous unsplit cases only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}

variable {L h m k : ℕ}

namespace Prepared
variable (D : Q.Prepared s h L)

def solve (v : Q.M) := D.cut.solve D.data.solve v

theorem bound (v : Q.M) : (D.solve v).val.number ≤
    Nat.log2 (Nat.card Q.G) + 2*(L-1) := by
  rw [two_mul]
  apply D.cut.output
  intro w
  apply (D.data.correct w).2.trans
  apply Nat.add_le_add_right
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right
    ((D.data.tail.U D.cut.branch).card_le_card_group.trans
      (D.cut.branch.through D.data.stable).card_le_card_group)

theorem correct (v : Q.M) :
    (∀ g, Q.P.error g = v ↔ (D.solve v).val.denotes g) ∧
    (D.solve v).val.number ≤ Nat.log2 (Nat.card Q.G) + 2*(L-1) ∧
    D.cut.restrict.reps.length ≤ L ∧
    D.cut.restrict.generators.length ≤ 2*s.val.length*L :=
  ⟨(D.solve v).property,D.bound v,D.cut.counts⟩
end Prepared

abbrev Prepare (pick : Choose.{u,v,w} p m k) (h L : ℕ) :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m),
    Hard pick Q s f → Hard pick Q.flip s f.flip → Q.Prepared s h L

variable {pick : Choose.{u,v,w} p m k} (D : Prepare pick h L)

def terminal : Terminal pick := fun Q s f a b => (D Q s f a b).solve

def viaForms (s : Q.Input) (f : Q.Fits m) : Q.Run := recurse pick (terminal D) Q s f

theorem viaForms_correct (s : Q.Input) (f : Q.Fits m) (v : Q.M) :
    (viaForms D s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (viaForms D s f v).reply.val.denotes g :=
  recursive_correct pick (terminal D) Q s f v

end Problem
end QIso.Tensor
