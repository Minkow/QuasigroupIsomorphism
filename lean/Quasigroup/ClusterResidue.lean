import Quasigroup.ClusterBatch

/-! A prime-slot restriction of a residue character. Integer division is exact on the p-torsion, including when p occurs with multiplicity in the modulus. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {n p : ℕ} [NeZero n] [NeZero p]

def digit (p : ℕ) (x : ZMod n) : ZMod p := ↑(p*x.val/n)

omit [NeZero p] in
theorem digit_exact {x : ZMod n} (h : p • x = 0) :
    n * (p*x.val/n) = p*x.val := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  exact (nsmul_eq_mul p x).symm.trans h

theorem digit_zero {x : ZMod n} (h : p • x = 0) : digit p x = 0 ↔ x = 0 := by
  have e : p*x.val/n < p := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos p))
  rw [digit,← ZMod.val_eq_zero,ZMod.val_natCast_of_lt e]
  constructor
  · intro a
    have b := digit_exact h
    rw [a,mul_zero] at b
    exact (ZMod.val_eq_zero x).mp ((mul_eq_zero.mp b.symm).resolve_left (NeZero.ne p))
  rintro rfl
  simp

omit [NeZero p] in
theorem digit_add {x y : ZMod n} (h : p • x = 0) (g : p • y = 0) :
    digit p (x+y) = digit p x + digit p y := by
  have r : (x+y).val ≡ x.val+y.val [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have e : p • (x+y) = 0 := by rw [smul_add,h,g,add_zero]
  rw [digit,digit,digit,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (NeZero.ne n)
  rw [mul_add,digit_exact e,digit_exact h,digit_exact g,← mul_add,mul_comm n p]
  exact r.mul_left' p

variable {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

omit [NeZero p] [NeZero n] in
theorem slot_annihilates (f : X →+ ZMod n) (x : X) : p • f x = 0 := by
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero]

def primeRow (p : ℕ) [Module (ZMod p) X] (f : X →+ ZMod n) : X →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun x => digit p (f x)) (by
    intro x y
    dsimp only
    rw [map_add,digit_add (slot_annihilates (p := p) f x) (slot_annihilates (p := p) f y)])).toZModLinearMap p

theorem row_zero (f : X →+ ZMod n) (x : X) :
    primeRow p f x = 0 ↔ f x = 0 := digit_zero (slot_annihilates f x)

end QIso.Cluster

