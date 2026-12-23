import Quasigroup.WittModel

/-! Recover the involution and the norm identity by evaluating reflexivity twice. This also works when every diagonal value vanishes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Symmetry
variable (B : Form K X)

variable [Nontrivial X]

theorem every (a : K) : ∃ x y : X, B x y = a := by
  obtain ⟨x,h⟩ := exists_ne (0:X)
  obtain ⟨y,u⟩ : ∃ y, B x y ≠ 0 := not_forall.mp (fun t => h (B.reg _ t))
  exact ⟨x,(a/B x y) • y,by rw [B.scale,div_mul_cancel₀ _ u]⟩

theorem double (a : K) : B.ε * B.σ B.ε * B.σ (B.σ a) = a := by
  obtain ⟨x,y,rfl⟩ := every B a
  rw [mul_assoc,←map_mul,← B.swap,← B.swap]

theorem scalar : B.ε * B.σ B.ε = 1 := by simpa using double B 1

def structureOf : Shape K where
  σ := B.σ
  invol a := by simpa only [scalar B,one_mul] using double B a
  η := -B.ε
  norm := by rw [map_neg,neg_mul_neg,scalar]

theorem cross (x y : X) : B x y + B y x = B x y - (structureOf B).star (B x y) := by
  change _ = B x y - (-B.ε)*B.σ (B x y)
  rw [neg_mul,sub_neg_eq_add,←B.swap]

theorem skew (h : ∀ x y, B x y = B y x) : (structureOf B).Skew := by
  intro a
  obtain ⟨x,y,rfl⟩ := every B a
  change _ + -B.ε * B.σ (B x y) = _
  rw [neg_mul,←B.swap,←h,add_neg_cancel]

end Symmetry

end QIso.Polar

