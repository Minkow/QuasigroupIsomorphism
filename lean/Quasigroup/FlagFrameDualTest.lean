import Quasigroup.FlagFramePolar

/-! Setwise stabilization moves into the primal space without loss. The inverse in the contragredient action is essential in both directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

theorem reversed {L : AddSubgroup B.V} {g : AddAut B.V}
    (h : setwise B L g) : setwise B L g⁻¹ := by
  have k : Holds (L.toZModSubmodule B.p) g := fun _ m => h _ m
  exact fun _ m => k.inv m

variable (Y : AddSubgroup (dual B).V)

theorem bipolar (f : (dual B).V) : f ∈ Y ↔ ∀ x ∈ polar B Y, value B x f = 0 := by
  letI := Fintype.ofFinite B.V
  letI := Fintype.ofFinite (dual B).V
  let D : Finset (dual B).V := univ.filter fun f => f ∈ Y
  let E : Finset (dual B).V := ann B.p (polar B Y)
  have a (f) : f ∈ D ↔ f ∈ Y := by simp [D]
  have b (f) : f ∈ E ↔ ∀ x ∈ polar B Y, value B x f = 0 := by
    simp only [E,ann,mem_filter,mem_univ,true_and]
    exact ⟨fun h _ m => h m,fun h _ m => h _ m⟩
  have e : D = E := by
    apply eq_of_subset_of_card_le
    · exact fun f h => (b f).mpr fun _ m => m f ((a f).mp h)
    have k : ↥D ≃ ↥Y := (Equiv.refl _).subtypeEquiv a
    rw [show E.card = (polar B Y).index from ann_size _,polar_index,←Nat.card_congr k,
      Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (a f).symm.trans ((e ▸ Iff.rfl : f ∈ D ↔ f ∈ E).trans (b f))

theorem polar_kept (g : AddAut B.V) : setwise (dual B) Y (contragredient B g) ↔
    setwise B (polar B Y) g := by
  constructor
  · intro h x m f u
    have v := reversed _ h f u
    have e := evaluate B g x ((contragredient B g)⁻¹ f)
    rw [show contragredient B g ((contragredient B g)⁻¹ f) = f from
      (contragredient B g).apply_symm_apply _] at e
    exact e.trans (m _ v)
  intro h f u
  apply (bipolar B Y _).mpr
  intro x m
  have e := evaluate B g (g⁻¹ x) f
  rw [show g (g⁻¹ x) = x from g.apply_symm_apply _] at e
  exact e.trans (reversed B h _ m _ u)

end QIso.FlagFrame

