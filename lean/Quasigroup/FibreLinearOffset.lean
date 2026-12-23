import Quasigroup.FibreArcRows
import Quasigroup.FibreArcExtend

/-! Choose the first acceptable tuple by a local Boolean scan. All choices define the same local coset, and the quotient class is intrinsic. -/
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

def offsets (D : Extension K π) (q : BatchSlice.Test B) (strip : J → Finset I) (g : H) :
    Offsets K strip := fun j =>
  letI := Fintype.ofFinite (Tuple K (strip j))
  first (direct D q strip g j)

include m in
theorem member (j : J) : offsets D q strip g j ∈ coset (m.offset g j) (A.rows j) := by
  letI := Fintype.ofFinite (Tuple K (strip j))
  rw [← direct_iff m q g j]
  apply FibreArc.accepts
  exact ⟨m.offset g j,(direct_iff m q g _ _).mpr
    (mem_coset.mpr ⟨_,(A.rows j).one_mem,mul_one _⟩)⟩

include m in
theorem consistent (x : ∀ i, K i) :
    A.accepts (offsets D q strip g) x ↔ A.accepts (m.offset g) x := by
  apply forall_congr'
  intro j
  exact (difference (member m q g j)).symm

include m in
theorem accepted (x : ∀ i, K i) :
    (∀ j, B.ok (g*D.shift x) j) ↔ A.accepts (offsets D q strip g) x :=
  (m.all g x).trans (consistent m q g x).symm

end QIso.FibreLinear

