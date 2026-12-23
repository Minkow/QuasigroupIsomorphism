import Quasigroup.QuadCentral

/-! Existence of a complex phase on every symmetric graph. The scalar-valued refinement will need a separate exponent check. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]

theorem Sym.integrate (b : Sym n G) : ∃ q : Phase G, q.B = b.lift := by
  obtain ⟨χ,h⟩ := detect b.center b.center_injective (primitive n)
  refine ⟨⟨fun x => χ (b.sectionAt x),b.lift,fun _ => χ.norm_apply _,?_⟩,rfl⟩
  intro y x
  dsimp only
  rw [b.equation,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,h,b.lift_apply,b.commute]

theorem integrable (B : Form G) : (∃ q : Phase G, q.B = B) ↔ B = transpose B := by
  constructor
  · rintro ⟨q,rfl⟩
    exact q.symmetric
  intro s
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  letI : Module (ZMod (Fintype.card G)) G :=
    AddCommGroup.zmodModule fun _ => addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
  have a := (Sym.scalar (Fintype.card G) B s).integrate
  rwa [Sym.scalar_lift] at a

end QIso.Fourier

