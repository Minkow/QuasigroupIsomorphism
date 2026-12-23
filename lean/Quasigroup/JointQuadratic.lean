import Quasigroup.JointDifferences
import Quasigroup.JointPairing

/-! Preservation of every invariant quadratic refinement follows from absence of invariant additive maps. The proof does not divide by two. -/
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

def polar (q : Q.X → D) (x y : Q.X) := q (x+y) - q x - q y

variable (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
  (big : 1 < Nat.card R) (pos : 0 < Q.a) (perf : Perfect H)
  (fix : Fixed R q)

include fix

omit [Module (ZMod p) D] in
theorem polar_fixed : Keeps R (polar (Q := Q) q) := by
  intro r h x y
  rw [polar,← map_add,fix r h,fix r h,fix r h,polar]

omit [Module (ZMod p) D] in
include n in
theorem difference_fixed (g : Q.Marginal) : Fixed R (fun x => q (g.val x) - q x) := by
  intro r hr x
  have e := fix _ (n.conj_mem _ hr g) (g.val x)
  simp only [comp,commuting.inv] at e
  dsimp only
  rw [fix r hr,e]

include n irr big in
theorem of_polar (keep : Keeps H (polar (Q := Q) q)) : Fixed H q := by
  intro g hg x
  apply sub_eq_zero.mp
  apply equal_additive irr big _ (difference_fixed n fix g) x
  intro y z
  have h := keep g hg y z
  rw [polar,polar,← map_add] at h
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h using 1
  abel

include n irr big pos perf in
theorem quadratic (A : Pairing (polar (Q := Q) q)) : Fixed H q :=
  of_polar n irr big fix (A.preserves n irr (polar_fixed fix) pos perf)

end Invariants

namespace Anchor
variable (A : Q.Anchor) (s : Q.Input) (b : Q.Base k) (fits : Q.Fits m) (high : 20*m ≤ k)
  {D : Type t} [AddCommGroup D] [Module (ZMod p) D] {q : Q.X → D}
include b fits high

theorem same_quadratic (a : Invariants.Pairing (Invariants.polar (Q := Q) q)) :
    Invariants.Fixed (Q.stableGroup s) q ↔ Invariants.Fixed A.R q :=
  ⟨fun h g m => h g (A.contained s m),fun h =>
    Invariants.quadratic A.normal (A.simple_action b fits high)
      ((Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans_lt (A.exceeds b fits high))
      b.pos (Q.stable_perfect s) h a⟩

end Anchor

end QIso.Tensor.Problem
