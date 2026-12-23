import Quasigroup.FlagShearDrop

/-! Conjugation preserves the amount by which the action lowers the flag. Compare two products before taking their quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
namespace Filtration
variable (F : Filtration A ρ h) {g f : G}

theorem undo (g : G) (i : I) (x : (A i).V) :
    ρ g i (ρ g⁻¹ i x) = x := by
  rw [map_inv,Pi.inv_apply]
  exact (ρ g i).apply_symm_apply x

theorem normal (s : ℕ) : (F.level s).Normal := by
  constructor
  intro g hg f i j x hx
  have u := (show F.Deep s g from hg) i j _ (F.stable f⁻¹ i _ x hx)
  have y := F.stable f i j _ u
  rw [map_sub,undo] at y
  rw [map_mul,map_mul]
  exact y

theorem quotient (v : ∀ i j x, x ∈ F.cut i (j+s) →
    ρ g i x - ρ f i x ∈ F.cut i j) : g/f ∈ F.level s := by
  intro i j x hx
  have t := v i j _ (F.stable f⁻¹ i _ x hx)
  rw [undo] at t
  rw [div_eq_mul_inv,map_mul]
  exact t

theorem linearize (a : g ∈ F.level s) (b : f ∈ F.level s) (i : I) (j : ℕ)
    (x : (A i).V) (hx : x ∈ F.cut i (j+2*s)) :
    (ρ (g*f) i x - x) - ((ρ g i x - x) + (ρ f i x - x)) ∈ F.cut i j := by
  rw [two_mul,←Nat.add_assoc] at hx
  have u := (show F.Deep s f from b) i (j+s) x hx
  have v := (show F.Deep s g from a) i j _ u
  rw [map_sub] at v
  rw [map_mul,Pi.mul_apply,AddAut.mul_apply]
  convert v using 1
  abel

end Filtration

end QIso.FlagShear

