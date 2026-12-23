import Quasigroup.JointFramePolar
import Quasigroup.CyclicSimple

/-! Every additive subgroup containing the displacements of all vectors by the listed generators is the whole space, for a nontrivial irreducible faithful action. -/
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

variable (T : AddSubgroup Q.X)
  (l : ∀ g ∈ S.list, ∀ x : Q.X, g.val.val x - x ∈ T)
include l

theorem listed (g : R) : ∀ x : Q.X, g.val.val x - x ∈ T := by
  have hg : g ∈ groupOf S.list := by rw [S.generate]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g m => exact l g m
  | one => exact fun x => show x - x ∈ T by rw [sub_self]; exact T.zero_mem
  | mul g h _ _ u v =>
    intro x
    have e := T.add_mem (u (h.val.val x)) (v x)
    rw [sub_add_sub_cancel] at e
    exact e
  | inv g _ u =>
    intro x
    have e := T.neg_mem (u (g.val.val.symm x))
    rw [g.val.val.apply_symm_apply,neg_sub] at e
    exact e

theorem covers (irr : ¬ Reducible (Q.preimage R) p Q.X) (big : 1 < Nat.card R) :
    ∀ x : Q.X, x ∈ T := by
  obtain ⟨g,h,x,m⟩ := Invariants.moves big
  apply CyclicScan.from_simple irr _ (sub_ne_zero.mpr m) T _ (listed S T l ⟨g,h⟩ x)
  intro a y u
  have e := T.add_mem (listed S T l ⟨Q.singleMap a.val,a.property⟩ y) u
  rw [sub_add_cancel] at e
  exact e

end Frames

end QIso.Tensor.Problem
