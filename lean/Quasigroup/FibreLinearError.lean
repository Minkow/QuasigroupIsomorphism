import Quasigroup.FibreLinearRight

/-! Compute the comparison target and the source cocycle from scans. The scan gives a right correction on a source row. Moving it to the target row is essential. -/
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

include m

omit [∀ i, Finite (K i)] in
theorem at_row {h : H} {j : J} (ok : (m.compare c).allowed h j) :
    (m.laws c).err h j = (m.compare c).target j :=
  ((m.compare c).row ((m.compare c).lifts j).choose_spec h).mp ok

theorem subtract :
    (m.laws c).err g - (m.laws c).onD g (rhs D A q g c) = (m.compare c).target := by
  funext j
  let y := point D q g c strip (B.back g j)
  have h := at_row m c (point_pass m q g c j)
  have b : (c.equations A).boundary y ((m.laws c).back g j) =
      rhs D A q g c ((m.laws c).back g j) := point_value g c A D q (B.back g j)
  have e : (m.laws c).onD g ((c.equations A).boundary y) j =
      (m.laws c).onD g (rhs D A q g c) j := by
    rw [← (m.laws c).intertwine]
    exact (m.laws c).at_target g j b
  change (m.laws c).err (g*(D.linear c).shift y) j = _ at h
  rw [(m.laws c).law,(m.laws c).minus,map_neg,Pi.add_apply,Pi.neg_apply,e,← sub_eq_add_neg] at h
  exact h

theorem goal : (m.compare c).target = -rhs D A q 1 c := by
  have e := subtract m q 1 c
  rw [(m.laws c).trivial_error,(m.laws c).on_id,LinearMap.id_apply,zero_sub] at e
  exact e.symm

theorem error :
    (m.laws c).err g = (m.laws c).onD g (rhs D A q g c) - rhs D A q 1 c := by
  have e := subtract m q g c
  rw [goal m q c] at e
  rw [sub_eq_iff_eq_add.mp e,add_comm,sub_eq_add_neg]

end QIso.FibreLinear

