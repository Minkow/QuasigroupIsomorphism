import Quasigroup.JointCommutant

/-! Conjugation of the commuting algebra by the ambient marginal group, with all scalar operations still over the prime field. -/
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

namespace commuting
variable (n : R.Normal) (g h : Q.Marginal) (f : commuting R)

def conjugate : Lin (ZMod p) Q.X :=
  (g.val.toAddMonoidHom.toZModLinearMap p).comp
    (f.val.comp ((g⁻¹).val.toAddMonoidHom.toZModLinearMap p))

theorem apply (x : Q.X) : conjugate g f x = g.val (f.val ((g⁻¹).val x)) := rfl

theorem comp (x : Q.X) : (g*h).val x = g.val (h.val x) := rfl

theorem inv (x : Q.X) : (g⁻¹).val (g.val x) = x := g.val.symm_apply_apply x

theorem back (x : Q.X) : g.val ((g⁻¹).val x) = x := g.val.apply_symm_apply x

include n in
theorem closed : conjugate g f ∈ commuting R := by
  intro r x
  let t : R := ⟨g⁻¹*r.val*g,by simpa only [inv_inv] using n.conj_mem _ r.property g⁻¹⟩
  have e := f.property t ((g⁻¹).val x)
  change f.val ((g⁻¹*r.val*g).val ((g⁻¹).val x)) =
    (g⁻¹*r.val*g).val (f.val ((g⁻¹).val x)) at e
  rw [comp,back,comp,comp,comp] at e
  rw [apply,apply,e,back]

def twist : commuting R := ⟨conjugate g f,closed n g f⟩

theorem twist_apply (x : Q.X) : (twist n g f).val x = g.val (f.val ((g⁻¹).val x)) := rfl

theorem twist_comp : twist n (g*h) f = twist n g (twist n h f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [twist_apply,twist_apply,twist_apply,mul_inv_rev,comp,comp]

theorem twist_one : twist n 1 f = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [twist_apply,inv_one]
  rfl

end commuting

end QIso.Tensor.Problem
