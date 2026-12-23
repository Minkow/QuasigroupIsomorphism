import Quasigroup.MedianErrors

/-! The annihilator list has exactly the index of the projected domain. Its size is measured before testing for a nonzero entry. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {U : AddSubgroup (X × Y)} {P : Finset (X × Y)} {xs : List X}

open Shifts

omit [DecidableEq Y] in
theorem tests_card (full : ∀ x, x ∈ xs) (rep : Names P U) :
    (tests xs P).card = (domain U).index := by
  classical
  let D := domain U
  let q := QuotientAddGroup.mk' D
  letI : Module (ZMod (Fintype.card X)) (X ⧸ D) :=
    AddCommGroup.zmodModule fun x => by
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective D x
      rw [← map_nsmul,annihilates,map_zero]
  letI : Fintype (X ⧸ D) := Fintype.ofFinite _
  letI : Fintype ((X ⧸ D) →+ ZMod (Fintype.card X)) :=
    Fintype.ofEquiv (Fourier.Dual (X ⧸ D)) coordinates
  let g := fun f : (X ⧸ D) →+ ZMod (Fintype.card X) => ⇑(f.comp q)
  have inj : Function.Injective g := by
    intro f h e
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective D x
    exact congrFun e a
  have h : tests xs P = univ.image g := by
    ext f
    rw [test_iff full rep,mem_image]
    constructor
    · rintro ⟨h,rfl,u⟩
      exact ⟨QuotientAddGroup.lift D h u,mem_univ _,rfl⟩
    rintro ⟨a,_,rfl⟩
    refine ⟨a.comp q,rfl,fun x hx => ?_⟩
    rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,
      show q x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx,map_zero]
  rw [h,card_image_of_injective _ inj,card_univ,row_count,← Nat.card_eq_fintype_card]
  rfl

omit [DecidableEq Y] in
theorem onto (full : ∀ x, x ∈ xs) (rep : Names P U)
    (clean : ∀ f ∈ tests xs P, f = 0) : domain U = ⊤ := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  apply top_unique
  intro x _
  by_contra e
  obtain ⟨g,v,c⟩ := distinguish (m := Fintype.card X) e
  exact c (congrFun (clean _ ((test_iff full rep _).mpr ⟨g,rfl,v⟩)) x)

omit [Fintype X] in
theorem unique_outputs (rep : Names P U) (clean : ∀ y ∈ values P, y = 0) :
    vertical U = ⊥ :=
  bot_unique (fun y h => AddSubgroup.mem_bot.mpr (clean y ((value_iff rep y).mpr h)))

end QIso.Median

