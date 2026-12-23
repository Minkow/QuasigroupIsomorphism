import Quasigroup.ScorePass

/-! One Parseval identity for each unit, valid for a linear or quadratic scan and for arbitrary cyclic exponents. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)

def rotate (u : ZMod n) (χ : Dual G) : Dual G :=
  (primitive n).compAddMonoidHom (u • row n χ)

omit [Fintype G] in
theorem rotate_at (u : ZMod n) (χ : Dual G) (x : G) :
    rotate u χ x = primitive n (u * row n χ x) := rfl

omit [Fintype G] in
theorem inj {u : ZMod n} (v : IsUnit u) :
    Function.Injective (rotate u (G := G)) := by
  intro χ ψ h
  ext x
  have r : u * row n χ x = u * row n ψ x :=
    primitive_inj (congrArg (fun ξ : Dual G => ξ x) h)
  exact (eval_row χ x).symm.trans ((congrArg (primitive n) (v.mul_left_cancel r)).trans
    (eval_row ψ x))

theorem coefficient (u : ZMod n) (χ : Dual G) :
    mean (wave g (fun x => q x + row n χ x) u) = hat (wave g q u) (rotate u χ) := by
  apply mean_congr
  intro x
  rw [wave,wave,rotate_at,mul_add,AddChar.map_add_eq_mul,map_mul,mul_assoc]

omit [Module (ZMod n) G] [AddCommGroup G] in
theorem energy_eq (u : ZMod n) : energy (wave g q u) = energy (complex g) := by
  apply mean_congr
  intro x
  simp only [wave,complex,norm_mul,Complex.norm_conj,AddChar.norm_apply,mul_one]

theorem all_shifts {u : ZMod n} (v : IsUnit u) :
    ∑ χ : Dual G, ‖mean (wave g (fun x => q x + row n χ x) u)‖^2 = energy (complex g) := by
  let e : Dual G ≃ Dual G := Equiv.ofBijective (rotate u)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj v,rfl⟩)
  simp_rw [coefficient]
  exact (e.sum_comp (fun ξ => ‖hat (wave g q u) ξ‖^2)).trans
    ((parseval _).trans (energy_eq g q u))

end QIso.Fourier.Score

