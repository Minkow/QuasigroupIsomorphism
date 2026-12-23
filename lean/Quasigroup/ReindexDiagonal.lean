import Quasigroup.ReindexForm

/-! Diagonal witnesses are intrinsic. This includes vanishing of all diagonals, which decides whether the scalar scan may start. -/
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
variable [Module (ZMod n) G] [Module (ZMod n) H]

omit [Fintype G] [Fintype H] in
theorem diag_apply (B : Form H) (x : G) :
    diag n (form E B) x = diag n B (E x) := by
  unfold Score.diag
  by_cases s : B = transpose B
  · rw [dif_pos s,dif_pos ((symmetric E B).mpr s)]
    change n.choose 2 • row n (form E B x) x = n.choose 2 • row n (B (E x)) (E x)
    congr 1
    exact primitive_inj (by rw [eval_row,eval_row,eval])
  rw [dif_neg s,dif_neg (mt (symmetric E B).mp s)]
  rfl

variable {E}
namespace Aligned
variable (a : Aligned E M N)
include a

theorem diag_mem {φ : H →+ ZMod n} (m : φ ∈ diagonals n N) :
    φ.comp E.toAddMonoidHom ∈ diagonals n M := by
  obtain ⟨B,_,rfl⟩ := mem_image.mp m
  exact mem_image.mpr ⟨a.maps B,mem_univ _,AddMonoidHom.ext (diag_apply E B.val)⟩

omit [Fintype G] [Fintype H] in
theorem reg (h : Regular n M) : Regular n N := by
  rw [diag_zero] at h ⊢
  intro B
  ext x
  obtain ⟨y,rfl⟩ := E.surjective x
  rw [← diag_apply]
  exact DFunLike.congr_fun (h (a.maps B)) y

omit [Fintype G] [Fintype H] in
theorem reg_iff : Regular n M ↔ Regular n N := ⟨a.reg,a.reverse.reg⟩
end Aligned

end QIso.Fourier.Reindex

