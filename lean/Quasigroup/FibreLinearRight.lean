import Quasigroup.FibreLinearFixed
import Quasigroup.ModelChart

/-! A scanned right translate can be represented by a vector supported on just that row. Both the induced quotient value and the target-indexed test are tracked. -/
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

def point (D : Extension K π) (q : BatchSlice.Test B) (g : H) (c : Chart p K)
    (strip : J → Finset I) (j : J) :=
  c.encode.symm (extend (strip j) (offsets D q strip g j))

theorem point_value (A : System K strip) (D : Extension K π) (q : BatchSlice.Test B) (j : J) :
    (c.equations A).boundary (point D q g c strip j) j = rhs D A q g c j := by
  have e : Active.read K (strip j) (c.encode (point D q g c strip j)) = offsets D q strip g j :=
    by rw [point,Equiv.apply_symm_apply,extended]
  rw [Rows.value,rhs,Chart.target]
  congr 1
  exact (c.slot _).injective (e.trans (Equiv.apply_symm_apply _ _).symm)

omit [Fact p.Prime] in
include m in
theorem point_ok (j : J) :
    B.ok (g*(D.linear c).shift (point D q g c strip j)) j := by
  change B.ok (g*D.shift (c.encode (point D q g c strip j))) j
  rw [m.fixed,point,Equiv.apply_symm_apply,extended]
  exact member m q g j

include m in
theorem point_pass (j : J) :
    (m.compare c).allowed (g*(D.linear c).shift (point D q g c strip (B.back g j))) j := by
  generalize ex : point D q g c strip (B.back g j) = x
  change B.ok _ (B.back (g*(D.linear c).shift x) j)
  rw [B.back_equal (show π (g*(D.linear c).shift x) = π g from
    by rw [map_mul,(D.linear c).projected,mul_one]),←ex]
  exact point_ok m q g c _

end QIso.FibreLinear

