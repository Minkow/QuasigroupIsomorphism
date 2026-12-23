import Quasigroup.Spectrum
import Mathlib.Algebra.Module.ZMod

/-! A single cyclic coordinate per character. All the operations on the
actual input are integer operations. Characters are used only in the proof. -/
namespace QIso.Shifts
open QIso.Fourier
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A] [Module (ZMod n) A]

def primitive (n : ℕ) [NeZero n] : Dual (ZMod n) where
  toFun j := (AddChar.zmodAddEquiv j) 1
  map_zero_eq_one' := by rw [map_zero AddChar.zmodAddEquiv,AddChar.zero_apply]
  map_add_eq_mul' _ _ := by rw [map_add AddChar.zmodAddEquiv,AddChar.add_apply]

theorem primitive_faithful (j : ZMod n) : primitive n j = 1 ↔ j = 0 := by
  constructor
  · intro h
    change (AddChar.zmodAddEquiv j) 1 = 1 at h
    apply AddChar.zmodAddEquiv.injective
    rw [map_zero]
    ext k
    have he : k.val • (1 : ZMod n) = k := by simp
    rw [← he,AddChar.map_nsmul_eq_pow,h,one_pow,AddChar.zero_apply]
  · rintro rfl
    exact AddChar.map_zero_eq_one _

theorem primitive_inj : Function.Injective (primitive n) := by
  intro i j h
  have he := (primitive_faithful (i-j)).mp (by
    rw [AddChar.map_sub_eq_div,h]
    exact div_self (norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero)))
  exact sub_eq_zero.mp he

def radial (χ : Dual A) (x : A) : Dual (ZMod n) :=
  χ.compAddMonoidHom (LinearMap.toSpanSingleton (ZMod n) A x).toAddMonoidHom

omit [NeZero n] in
theorem radial_add (χ : Dual A) (x y : A) :
    radial (n := n) χ (x+y) = radial χ x + radial χ y := by
  ext j
  change χ (j • (x+y)) = χ (j • x) * χ (j • y)
  rw [smul_add, AddChar.map_add_eq_mul]

def row (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] [Module (ZMod n) A]
    (χ : Dual A) : A →+ ZMod n where
  toFun x := AddChar.zmodAddEquiv.symm (radial χ x)
  map_zero' := by
    have he : radial (n := n) χ 0 = 0 := by
      ext i
      change χ (i • (0:A)) = 1
      rw [smul_zero, AddChar.map_zero_eq_one]
    rw [he,map_zero]
  map_add' x y := by rw [radial_add,map_add]

theorem eval_row (χ : Dual A) (x : A) : primitive n (row n χ x) = χ x := by
  change (AddChar.zmodAddEquiv (AddChar.zmodAddEquiv.symm (radial (n := n) χ x))) 1 = _
  rw [AddEquiv.apply_symm_apply]
  change χ ((1 : ZMod n) • x) = _
  rw [one_smul]

def coordinates : Dual A ≃ (A →+ ZMod n) where
  toFun := row n
  invFun φ := (primitive n).compAddMonoidHom φ
  left_inv χ := by ext x; exact eval_row χ x
  right_inv φ := by
    ext x
    apply primitive_inj
    rw [eval_row,AddChar.compAddMonoidHom_apply]

theorem row_count [Fintype A] [Fintype (A →+ ZMod n)] :
    Fintype.card (A →+ ZMod n) = Fintype.card A :=
  (Fintype.card_congr (coordinates (A := A) (n := n)).symm).trans AddChar.card_eq

end
end QIso.Shifts
