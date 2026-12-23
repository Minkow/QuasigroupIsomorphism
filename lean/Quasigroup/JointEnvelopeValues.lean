import Quasigroup.JointEnvelope

/-! Prime-field tests on the envelope imply the same identities with values in any prime-field module. Scalar multiplications from any extension field are included. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Invariants
open commuting
variable {D : Type t} [AddCommGroup D] [Module (ZMod p) D]
  {B : Q.X → Q.X → D} {q : Q.X → D}

variable {g : Q.Marginal} (w : g ∈ envelope R)

include w in
theorem vector_pair (a : Pairing (Q := Q) B) (fix : Keeps R B) (x y : Q.X) :
    B (g.val x) (g.val y) = B x y := by
  apply Module.eval_apply_injective (ZMod p)
  apply LinearMap.ext
  intro f
  exact (show Respects R g from w).form _ (a.fixed f fix) x y

theorem polar_composition (q : Q.X → D) (f : Dual (ZMod p) D) (x y : Q.X) :
    polar (Q := Q) (fun v => f (q v)) x y = f (polar (Q := Q) q x y) := by
  simp only [polar,map_sub]

include w in
theorem vector_quad (a : Pairing (polar (Q := Q) q)) (fix : Fixed R q) (x : Q.X) :
    q (g.val x) = q x := by
  apply Module.eval_apply_injective (ZMod p)
  apply LinearMap.ext
  intro f
  apply (show Respects R g from w).quadratic (fun v => f (q v)) _ _ x
  · constructor
    · intro y z t
      simp only [polar_composition,a.left,map_add]
    intro y z t
    simp only [polar_composition,a.right,map_add]
  exact fun r m y => congrArg f (fix r m y)

def Over (K : Type t) [Field K] [Module K Q.X] (R : Subgroup Q.Marginal) :=
  ∀ g ∈ R, ∀ (a : K) (x : Q.X), g.val (a • x) = a • g.val x

theorem extension {K : Type t} [Field K] [Module K Q.X] (e : Over K R) :
    Over K (envelope R) := by
  intro g hg a x
  let f : Lin (ZMod p) Q.X :=
    (AddMonoidHom.mk' (fun y : Q.X => a • y) (smul_add a)).toZModLinearMap p
  have z : f ∈ commuting R := fun r y => (e r.val r.property a y).symm
  exact ((show Respects R g from hg).scalar ⟨f,z⟩ x).symm

end Invariants

end QIso.Tensor.Problem
