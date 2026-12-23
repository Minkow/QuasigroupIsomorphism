import Quasigroup.Spectrum

/-! Orthogonality after conditioning, with an exact kernel-density bound. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section
open scoped Classical

variable {G : Type*} [AddCommGroup G]

def transpose (B : Form G) : Form G where
  toFun x := (AddChar.doubleDualEmb x).compAddMonoidHom B
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem transpose_apply (B : Form G) (x y : G) : transpose B x y = B y x := rfl

variable [Fintype G]

theorem skew_apply (B : Form G) (x y : G) :
    (B - transpose B) y x = B y x * conj (B x y) := by
  rw [AddMonoidHom.sub_apply, sub_char, transpose_apply]

def density (P : G → Prop) : ℝ := mean fun y => if P y then (1:ℝ) else 0

omit [AddCommGroup G] in
theorem density_card (P : G → Prop) :
    density P = (univ.filter P).card / (Fintype.card G : ℝ) := by
  simp [density, mean]

theorem orth (χ : Dual G) :
    mean (fun x => χ x) = if χ = 0 then (1:ℂ) else 0 := by
  by_cases h : χ = 0
  · simp [h]
  · rw [if_neg h, mean, AddChar.sum_eq_zero_iff_ne_zero.mpr h, zero_div]

theorem norm_orth (χ : Dual G) :
    ‖mean (fun x => χ x)‖ = if χ = 0 then (1:ℝ) else 0 := by
  rw [orth]
  split <;> simp

theorem mean_permute {A B C K : Type*} [Fintype A] [Fintype B] [Fintype C] [Field K]
    (f : A → B → C → K) :
    mean (fun a => mean (fun b => mean (f a b))) =
    mean (fun b => mean (fun c => mean (fun a => f a b c))) := by
  rw [mean_comm (fun a b => mean (f a b))]
  exact mean_congr fun b => mean_comm fun a => f a b

theorem triple_bound (B : Form G) {W : G → ℂ} (hw : Small W) (y z : G) :
    ‖mean (fun x => W y * B y x * conj (W z * B z x))‖ ≤
      if B (y-z) = 0 then (1:ℝ) else 0 := by
  rw [← norm_orth]
  have he : mean (fun x => W y * B y x * conj (W z * B z x)) =
      (W y * conj (W z)) * mean (fun x => B (y-z) x) := by
    rw [← mean_left]
    refine mean_congr fun x => ?_
    rw [map_sub, sub_char, map_mul]
    ring
  rw [he, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact unit_mul (hw _) (by rw [Complex.norm_conj]; exact hw _)

/-- A bilinear average is small unless the character map has a large kernel. -/
theorem bilinear (B : Form G) {V W : G → ℂ} (hv : Small V) (hw : Small W) :
    ‖mean (fun x => mean (fun y => V x * W y * B y x))‖ ^ 2 ≤
      density (fun y => B y = 0) := by
  simp only [mul_assoc, mean_left]
  let F (x y : G) := W y * B y x
  refine (mean_CS_mul hv (fun x => mean (F x))).trans ?_
  have h0 : 0 ≤ mean fun x => ‖mean (F x)‖ ^ 2 := mean_nonneg fun _ => sq_nonneg _
  rw [← coe_norm h0, coe_mean]
  simp only [mean_square]
  rw [mean_permute (fun x y z => F x y * conj (F x z))]
  refine norm_mean_bound fun y => (norm_mean_le _).trans ?_
  unfold density
  rw [← mean_comp (Equiv.subLeft y) (fun t => if B t = 0 then (1:ℝ) else 0)]
  exact mean_le fun z => triple_bound B hw y z

end
end QIso.Fourier
