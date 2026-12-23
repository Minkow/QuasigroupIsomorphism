import Quasigroup.FibreLinearOffset
import Quasigroup.FibreLinearSize

/-! For a prescribed base point, the accepted shifts are exactly the solutions of one matrix equation assembled from Boolean row scans. Both outcomes are certified. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLinear
open Glue Glue.Active Glue.Active.System FibreArc Gluing
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {A : System K strip}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable [∀ i, Finite (K i)] (m : Model D B A) (q : BatchSlice.Test B) (g : H)

variable {p : ℕ} [Fact p.Prime] (c : Chart p K)

def rhs (D : Extension K π) (A : System K strip) (q : BatchSlice.Test B) (g : H) (c : Chart p K) :=
  c.target A (offsets D q strip g)

include m in
theorem equation (x : Space c.E) :
    (c.equations A).boundary x = rhs D A q g c ↔
    ∀ j, B.ok (g*D.shift (c.encode x)) j :=
  (c.exact A _ x).trans (accepted m q g _).symm

include m in
theorem feasible :
    (∃ x, (c.equations A).boundary x = rhs D A q g c) ↔
    ∃ h, π h = π g ∧ ∀ j, B.ok h j := by
  rw [m.choices]
  exact (c.feasible A _).trans (exists_congr (consistent m q g))

variable [Fintype I] [Fintype J]

def lift (D : Extension K π) (A : System K strip) (q : BatchSlice.Test B) (g : H) (c : Chart p K) :=
  g*D.shift (c.encode (solve (c.equations A) (rhs D A q g c)))

include m in
theorem lifted (h : ∃ u, π u = π g ∧ ∀ j, B.ok u j) :
    π (lift D A q g c) = π g ∧ ∀ j, B.ok (lift D A q g c) j :=
  ⟨by rw [lift,map_mul,D.projected,mul_one],
    (equation m q g c _).mp (found _ ((feasible m q g c).mpr h))⟩

include m in
theorem denied :
    Elimination.Dense.solve (matrix (c.equations A) (rhs D A q g c)) = none ↔
    ¬∃ u, π u = π g ∧ ∀ j, B.ok u j :=
  (empty_iff _ _).trans (not_congr (feasible m q g c))

end QIso.FibreLinear

