import Quasigroup.ScoreExits

/-! Pull both inputs of a bilinear form back by the given additive bijection. Membership equivalence is enough to transport the whole matrix group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}

def form (B : Form H) : Form G :=
  AddMonoidHom.mk' (fun x => (B (E x)).compAddMonoidHom E.toAddMonoidHom) (by
    intro x y
    ext z
    simp)

def Aligned (E : G ≃+ H) (M : AddSubgroup (Form G)) (N : AddSubgroup (Form H)) :=
  ∀ B : Form H, form E B ∈ M ↔ B ∈ N

section
omit [Fintype G] [Fintype H]
theorem eval (B : Form H) (x y : G) : form E B x y = B (E x) (E y) := rfl

theorem undo (B : Form G) : form E (form E.symm B) = B := by
  ext x y
  simp only [eval,AddEquiv.symm_apply_apply]

theorem invert (B : Form H) : form E.symm (form E B) = B := by
  ext x y
  simp only [eval,AddEquiv.apply_symm_apply]

theorem commute (B : Form H) : form E (transpose B) = transpose (form E B) := by
  ext x y
  rfl

theorem symmetric (B : Form H) : form E B = transpose (form E B) ↔ B = transpose B := by
  rw [← commute]
  exact (Function.LeftInverse.injective (invert E)).eq_iff

variable {E}
namespace Aligned
variable (a : Aligned E M N)

include a in
theorem reverse : Aligned E.symm N M := by
  intro B
  rw [← a,undo]

def maps : N ≃ M where
  toFun u := ⟨form E u.val,(a _).mpr u.property⟩
  invFun v := ⟨form E.symm v.val,(a.reverse _).mpr v.property⟩
  left_inv _ := Subtype.ext (invert E _)
  right_inv _ := Subtype.ext (undo E _)

end Aligned
end
namespace Aligned
variable {E} (a : Aligned E M N)
include a in
theorem amount : slots M = slots N := by
  rw [slots,slots,Fintype.card_congr a.maps]
end Aligned

end QIso.Fourier.Reindex

