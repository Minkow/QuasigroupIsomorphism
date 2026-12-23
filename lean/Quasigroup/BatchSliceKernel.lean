import Quasigroup.BatchSliceLift

/-! Over a successful unary representative, the lists in the cache are precisely the new coordinate subgroups. This recovers the independent kernel by projection from the same row data. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500
variable [DecidableEq J] {g : H} {L : List (Atom K strip)}
    (m : Local D B A) (h : Exact D B g L)
variable (rows : List J) (er : ∀ j, j ∈ rows)
    [DecidableEq I] [∀ i, DecidableEq (K i)]
    (dom : ∀ i, List (K i)) (ed : ∀ i x, x ∈ dom i)

variable (rep : g ∈ D.unaryTest B)
include m h er ed rep

theorem at_one (i : I) : (1 : K i) ∈ options rows dom L i := by
  have p := (product_iff m h rows er dom ed 1).mp (by simpa only [map_one,mul_one] using rep)
  exact p i

theorem kernel (i : I) (z : K i) : z ∈ options rows dom L i ↔ z ∈ A.unary i := by
  have e := (product_iff m h rows er dom ed (Pi.mulSingle i z)).symm.trans
    ((m.unary_fiber g rep _).trans (A.unary_product _))
  constructor
  · intro hz
    suffices d : ∀ a, Pi.mulSingle i z a ∈ options rows dom L a by
      simpa only [Pi.mulSingle_eq_same] using e.mp d i
    intro a
    by_cases p : a = i
    · subst a
      simpa only [Pi.mulSingle_eq_same] using hz
    rw [Pi.mulSingle_eq_of_ne p]
    exact at_one m h rows er dom ed rep a
  intro hz
  suffices d : ∀ a, Pi.mulSingle i z a ∈ A.unary a by
    simpa only [Pi.mulSingle_eq_same] using e.mpr d i
  intro a
  by_cases p : a = i
  · subst a
    simpa only [Pi.mulSingle_eq_same] using hz
  rw [Pi.mulSingle_eq_of_ne p]
  exact Subgroup.one_mem _

end QIso.BatchSlice

