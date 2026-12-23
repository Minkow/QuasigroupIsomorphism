import Quasigroup.BatchSliceCache

/-! Read existential row tests and individual endpoint projections from the very same stored list. -/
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

include m h in
theorem has_iff (j : J) : has L j = true ↔ ∃ x, π x = π g ∧ B.ok x j := by
  rw [has,List.any_eq_true,lift m g j]
  constructor
  · rintro ⟨⟨t,x⟩,mem,p⟩
    change decide (t = j) = true at p
    obtain rfl := of_decide_eq_true p
    exact ⟨x,(h _).mp mem⟩
  rintro ⟨x,t⟩
  exact ⟨⟨j,x⟩,(h _).mpr t,decide_eq_true rfl⟩

variable [DecidableEq I] [∀ i, DecidableEq (K i)]

include m h in
theorem fits_iff (i : I) (z : K i) (j : J) : fits L i z j = true ↔ pin D B g i z j := by
  rw [fits,List.any_eq_true,local_pin m g i z j]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,x⟩,mem,e,p⟩
    change t = j at e
    subst t
    refine ⟨x,(h _).mp mem,fun a => ?_⟩
    simp only [dif_pos a,decide_eq_true_eq] at p
    exact p
  rintro ⟨x,t,e⟩
  refine ⟨⟨j,x⟩,(h _).mpr t,rfl,?_⟩
  split
  · exact decide_eq_true (e _)
  rfl

end QIso.BatchSlice

