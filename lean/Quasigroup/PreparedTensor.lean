import Quasigroup.JointRestore
import Quasigroup.FormReduction

/-! Data to check at the large-image leaf. There is a list of
kernel generators, a subgroup of the joint image and a simultaneous
form model on it. No transporter or affine solution is supplied. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable (Q : Problem.{u,v,w} p)

open Glue Schreier Congruence

structure Cut (s : Q.Input) (L : ℕ) where
  kernel : Q.KernelInput
  C : Subgroup Q.Joint
  index : C.index ≤ L
  test : Q.Joint → Bool
  exactTest : ∀ g, test g = true ↔ g ∈ C

variable {Q} {s : Q.Input} {L h : ℕ}

namespace Cut
variable (D : Q.Cut s L)

def restrict : Patch.Restriction D.C (s.val.map Q.projection) L :=
  Patch.buildRestriction _ D.test _ L D.exactTest (Q.projection_list s)
    (Reply.relative (by rw [Subgroup.relIndex_top_right]; exact D.index) le_top)

theorem counts : D.restrict.reps.length ≤ L ∧
    D.restrict.generators.length ≤ 2*s.val.length*L := by
  refine ⟨D.restrict.number,?_⟩
  simpa using D.restrict.size

abbrev branch := Q.projected.P.on D.C

def solve (solver : ∀ w, D.branch.Solution w) (v : Q.M) : Q.P.Solution v :=
  Q.restore D.kernel (D.restrict.merge Q.projected.P (Q.target v) solver)

theorem output (solver : ∀ w, D.branch.Solution w) (v : Q.M) {b : ℕ}
    (cap : ∀ w, (solver w).val.number ≤ Nat.log2 (Nat.card D.C) + b) :
    (D.solve solver v).val.number ≤ Nat.log2 (Nat.card Q.G) + (b+(L-1)) := by
  apply Q.restore_size
  apply (D.restrict.output Q.projected.P (Q.target v) solver cap).trans
  have a := D.C.card_le_card_group
  rw [← Nat.add_assoc,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_mono_right a) b) _
end Cut

variable (Q)
structure Prepared (s : Q.Input) (h L : ℕ) where
  cut : Q.Cut s L
  V : Type v
  [add : AddCommGroup V]
  [vec : Module (ZMod p) V]
  [dim : FiniteDimensional (ZMod p) V]
  tests : ℕ
  pins : ℕ
  fixed : ℕ
  width : finrank (ZMod p) V ≤ h
  size : tests ≤ h^4 ∧ pins ≤ h ∧ fixed ≤ h^2
  data : FormReduction cut.branch cut.restrict.generators
    (ZMod p) V (Fin tests) (Fin pins) (Fin fixed) (Q.a*Q.b) L L L

attribute [instance] Prepared.add Prepared.vec Prepared.dim

end Problem
end QIso.Tensor
