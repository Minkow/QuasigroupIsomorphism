import Supplement.PolarPair.Rotation
import Supplement.PolarPair.Values
import Supplement.LinearPair.Generators

/-!
# Lifting the cyclic shift

A power of a signed permutation can acquire additional signs. Only
nonvanishing is used in the fixed point calculation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 16 ≤ n} {s : ℕ}

theorem weight_power (w : Weights (LinearPair.std K room) A σ f) (r : ℕ) :
    ∃ h : Fin n → Kˣ, Weights (LinearPair.std K room) (A^r) (σ^r) h := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    intro v i
    simp
  | succ k ih =>
    obtain ⟨b,p⟩ := ih
    refine ⟨fun i => f ((σ^k) i) * b i,?_⟩
    intro v i
    rw [pow_succ',pow_succ',map_mul,MulAction.mul_smul,Equiv.Perm.mul_apply,w,p,Units.val_mul,
      mul_assoc]

def rotateBy (C : Chart O n) (A : Matrix.SpecialLinearGroup (Fin n) K) (r : ℕ) :=
  MulAut.conj (linear C (A^r))

theorem shift_zero (C : Chart O n) (A : Matrix.SpecialLinearGroup (Fin n) K) (g : V ≃ₗ[K] V) :
    rotateBy C A 0 g = g := by simp [rotateBy]

theorem fixed_shift {x y : V} {a : K} (b : g x = x) (k : a ≠ 0)
    (u : linear C (A^s) x = a • y) : rotateBy C A s g y = y := by
  have e : rotateBy C A s g (linear C (A^s) x) = linear C (A^s) x := by
    change linear C (A^s) (g ((linear C (A^s)).symm (linear C (A^s) x))) = _
    rw [LinearEquiv.symm_apply_apply,b]
  rw [u,map_smul] at e
  exact smul_right_injective V k e

theorem shift_mem (u : linear C A ∈ H) (b : g ∈ H) (r : ℕ) : rotateBy C A r g ∈ H := by
  have t : linear C (A^r) ∈ H := by rw [map_pow]; exact H.pow_mem u _
  exact H.mul_mem (H.mul_mem t b) (H.inv_mem t)

namespace Packet
variable (B : Packet C m)

theorem fixed (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (a : s ≤ 3) (ri : i.val ≤ 3) (rj : j.val ≤ 3) (p : s ≤ 2 ∨ j.val ≠ 0) :
    rotateBy C A s B.matrix (E C i) = E C i ∧ rotateBy C A s B.matrix (F C j) = F C j := by
  obtain ⟨b,t⟩ := weight_power w s
  have d (r : Fin n) (k : r.val ≤ 3) (c : Fin 16) (q : 4 ≤ c.val) (z : c.val ≤ 9) :
      (finRotate n ^ s) (site m c) ≠ r := by
    intro l
    have e := shifted (by change c.val + s < n; omega : (site m c).val + s < n)
    rw [l] at e
    change r.val = c.val + s at e
    omega
  constructor
  · obtain ⟨z,e⟩ := (finRotate n ^ s).surjective i
    obtain ⟨u,nz,j⟩ := scaled_E C t z
    rw [e] at j
    apply fixed_shift (B.fix_E _ _) nz j
    · exact fun r => d i ri 4 (by decide) (by decide) (r.symm ▸ e)
    exact fun r => d i ri 5 (by decide) (by decide) (r.symm ▸ e)
  obtain ⟨z,e⟩ := (finRotate n ^ s).surjective j
  obtain ⟨u,nz,l⟩ := scaled_F C t z
  rw [e] at l
  apply fixed_shift (B.fix_F _ _ _) nz l
  · exact fun r => d j rj 8 (by decide) (by decide) (r.symm ▸ e)
  · exact fun r => d j rj 9 (by decide) (by decide) (r.symm ▸ e)
  exact fun i r => clear_last m a rj p i (r.symm ▸ e)

theorem clear (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (a : s ≤ 3) (ri : i.val ≤ 3) (rj : j.val ≤ 3) (p : s ≤ 2 ∨ j.val ≠ 0)
    (ij : i ≠ j) (c : K) :
    Commute (rotateBy C A s B.matrix) (linear C (BlockTest.move K ij c)) := by
  obtain ⟨e,l⟩ := B.fixed w a ri rj p
  exact (elementary_step C ij c).commutes
    (shift_mem (linear_iso C (by omega) A) B.iso s) l (by rw [map_smul,e])

end Packet

end QIso.Supplement.PolarPair
