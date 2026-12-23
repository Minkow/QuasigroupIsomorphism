import Quasigroup.OutlineRigid

/-! A preliminary match lifts to a point bijection by independent choices inside equally sized fibres. Prescribe its entire restriction to the old table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
namespace Match
variable (m : Match A B d g)

variable (b : A.Root ≃ B.Root)
include m

theorem one (i : A.Names) : ∃ f : A.Fibre i ≃ B.Fibre (d i),
    ∀ x : A.Fibre i, ∀ y : A.Root, x.val = y.val → (f x).val = (b y).val := by
  by_cases e : i = A.zero
  · subst i
    rw [m.zero]
    refine ⟨b,fun x y h => ?_⟩
    exact congrArg (fun r : A.Root => (b r).val) (Subtype.ext h)
  have t := m.sizes i
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at t
  refine ⟨Fintype.equivOfCardEq t,fun x y h => ?_⟩
  exact (e (x.property.symm.trans ((congrArg A.name h).trans y.property))).elim

theorem lift : ∃ e : α ≃ β, (∀ x, d (A.name x) = B.name (e x)) ∧
    ∀ x : A.Root, e x.val = (b x).val := by
  choose maps u using m.one b
  exact ⟨assemble d maps,fun x => (assembled_name d maps x).symm,
    fun x => u _ _ x rfl⟩

end Match

end QIso.Outline

