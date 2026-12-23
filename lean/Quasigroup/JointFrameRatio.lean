import Quasigroup.JointFrameProbe
import Quasigroup.JointFramePolar

/-! All invariant prime-field forms are obtained from one detected form by precomposing its first slot with a commuting scalar. Both actions are the given ones. -/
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

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (S : Twins.Generators R)

theorem ratio (irr : ¬ Reducible (Q.preimage R) p Q.X)
    {F : BiMatrix Q} (fix : PrimeForm.Fixed R F) (nz : F ≠ 0) :
    ∃ c : commuting R, ∀ x y, initial S (c.val x) y = F x y := by
  obtain ⟨a,b⟩ := hits S F fix nz
  let d := PrimeForm.dual irr a b
  let f := d.symm.toLinearMap.comp F
  have e (x y : Q.X) : initial S (f x) y = F x y :=
    DFunLike.congr_fun (d.apply_symm_apply (F x)) y
  refine ⟨⟨f,?_⟩,e⟩
  intro r x
  apply (PrimeForm.bijective irr a b).1
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := r.val.val.surjective y
  rw [e,fix _ r.property,a _ r.property,e]

variable [Module (ZMod p) K] (τ : K →+ ZMod p)

def projectForm : BiMatrix Q :=
  (show Pairing (Q := Q) O.B.val from ⟨O.B.add_left,O.B.add⟩).component (τ.toZModLinearMap p)

theorem projected_nonzero (one : τ 1 = 1) (pos : 0 < Q.a) : projectForm O τ ≠ 0 := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨x,h⟩ := exists_ne (0:Q.X)
  obtain ⟨y,a⟩ := O.unit h
  intro e
  have v : τ (O.B y x) = 0 := DFunLike.congr_fun (LinearMap.congr_fun e y) x
  rw [a,one] at v
  exact one_ne_zero v

theorem project_all (one : τ 1 = 1) (pos : 0 < Q.a)
    (irr : ¬ Reducible (Q.preimage R) p Q.X) (pres : Keeps R (pairingOf O)) :
    ∃ c : commuting R, ∀ x y, initial S (c.val x) y = τ (O.B x y) :=
  ratio S irr (fun g t x y => congrArg τ (pres g t y x)) (projected_nonzero O τ one pos)

end Frames

end QIso.Tensor.Problem
