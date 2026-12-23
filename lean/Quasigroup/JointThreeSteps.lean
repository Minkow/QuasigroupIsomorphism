import Quasigroup.JointSpecial
import Quasigroup.JointCanonical

/-! After two derived steps the marginal group preserves all the low-degree invariants of any nontrivial irreducible normal image. A third takes its commutators. -/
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

abbrev series (Q : Problem.{u,v,w} p) := derived (⊤ : Subgroup Q.Marginal)

namespace Invariants
open commuting
variable (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
  (big : 1 < Nat.card R) (pos : 0 < Q.a)

include n irr pos in
theorem first : Q.series 1 ≤ (fieldAction n).ker := derived_le n pos irr

include n irr big pos in
theorem second : Q.series 2 ≤ envelope R := by
  have s := first n irr pos
  have lin : Q.series 2 ≤ (fieldAction n).ker := (commutator_le_self (Q.series 1)).trans s
  intro g h
  refine ⟨(kernel_iff n g).mp (lin h),fun _ f =>
    PrimeForm.derived_fixed n irr f pos s g h,?_⟩
  intro q a f
  have k : Keeps (Q.series 2) (polar (Q := Q) q) :=
    PrimeForm.derived_fixed n irr (a.fixed LinearMap.id (polar_fixed f)) pos s
  exact of_polar n irr big f k g h

include n irr big pos in
theorem third (perfect : Perfect R) (full : ⁅envelope R,envelope R⁆ ≤ R) :
    Q.series 3 = R := by
  have e := second n irr big pos
  exact le_antisymm ((commutator_mono e e).trans full) (perfect.contained le_top 3)

end Invariants

namespace Anchor
open Invariants
variable (A : Q.Anchor) (b : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k)

def ContainsDerived : Prop := ⁅envelope A.R,envelope A.R⁆ ≤ A.R

include b f high

theorem third (full : A.ContainsDerived) : Q.series 3 = A.R :=
  Invariants.third A.normal (A.simple_action b f high)
    ((Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans_lt (A.exceeds b f high))
    b.pos A.perfect full

theorem controlled (full : A.ContainsDerived) : A.Controls :=
  fun _ perf => (perf.contained le_top 3).trans_eq (A.third b f high full)

end Anchor

end QIso.Tensor.Problem
