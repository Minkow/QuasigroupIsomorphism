import Quasigroup.SteinbergTurn
import Mathlib.FieldTheory.Finite.Basic

/-!
# Signed permutations in arbitrary dimension

The computations in the natural representation need no central
extension. We use the same signed interchange in dimension two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}
open BlockTest.Standard
attribute [local instance] naturalAction
variable {g d s : SpecialLinearGroup N K} {σ : Equiv.Perm N} {c : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)}

def Signed (g : SpecialLinearGroup N K) (σ : Equiv.Perm N) (c : N → Kˣ) :=
  ∀ (v : N → K) i, (g • v) (σ i) = c i * v i

theorem exchange (e : i ≠ j) :
    Signed (move K e 1 * move K e.symm (-1) * move K e 1)
      (Equiv.swap i j) (Steinberg.signs i j 1) := by
  intro v k
  rw [MulAction.mul_smul,MulAction.mul_smul,Special.action,Special.action,Special.action]
  by_cases p : k = i
  · subst k
    simp [Steinberg.signs,e.symm]
  by_cases q : k = j
  · subst k
    simp [Steinberg.signs,e,e.symm]
  simp [Equiv.swap_apply_of_ne_of_ne p q,Steinberg.signs,p,q]

theorem signed (K : Type v) [Field K] (σ : Equiv.Perm N) :
    ∃ (g : SpecialLinearGroup N K) (c : N → Kˣ), Signed g σ c := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,fun _ => 1,by intro v i; simp⟩
  | swap_mul σ i j ij ih =>
    obtain ⟨g,f,w⟩ := ih
    let d := Steinberg.signs i j (1 : Kˣ)
    let r := move K ij 1 * move K ij.symm (-1) * move K ij 1
    refine ⟨r*g,fun k => d (σ k) * f k,?_⟩
    intro v k
    rw [MulAction.mul_smul,Equiv.Perm.mul_apply,exchange ij,w,Units.val_mul,mul_assoc]

theorem Signed.move (w : Signed g σ c) (e : i ≠ j) (a : K) :
    MulAut.conj g (BlockTest.move K e a) =
      BlockTest.move K (σ.injective.ne e) ((c i : K)*a/(c j : K)) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext k
  obtain ⟨m,rfl⟩ := σ.surjective k
  rw [w,Special.action,Special.action,Pi.add_apply,Pi.add_apply,w,w]
  by_cases z : m = i
  · subst m
    rw [Pi.single_eq_same,Pi.single_eq_same]
    field_simp
  rw [Pi.single_eq_of_ne z,Pi.single_eq_of_ne (σ.injective.ne z),add_zero,add_zero]

theorem Signed.diagonal (w : Signed g σ c) {u : N → K}
    (h : d.val = _root_.Matrix.diagonal u) (k : s.val = _root_.Matrix.diagonal (u ∘ σ.symm)) :
    g * d = s * g := by
  have act {a : SpecialLinearGroup N K} {t : N → K} (e : a.val = _root_.Matrix.diagonal t)
      (v : N → K) (i : N) : (a • v) i = t i * v i := by
    change (_root_.Matrix.mulVec a.val v) i = _
    rw [e,_root_.Matrix.mulVec_diagonal]
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [w,act h,act k,w,Function.comp_apply,σ.symm_apply_apply,mul_left_comm]

end QIso.Supplement.SL

/-!
# Signed permutations in the special linear group

The identity extension lets us reuse the existing root, interchange
and diagonal formulas over any field. Only nonvanishing of the signs
is needed for transporting a full root group.
-/
namespace QIso.Supplement.LinearPair
open Matrix Subgroup BlockTest Steinberg
open BlockTest.Standard
attribute [local instance] naturalAction
universe u
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {s t : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
  {g : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

def std (K : Type u) [Field K] (h : 5 ≤ Fintype.card N) :
    Cover N K (SpecialLinearGroup N K) where
  π := MonoidHom.id _
  onto := Function.surjective_id
  central := by rw [Separation.Extension.central_iff,MonoidHom.ker_id]; exact bot_le
  room := h

variable (h : 5 ≤ Fintype.card N)
include h

theorem root (ij : i ≠ j) (a : K) : (std K h).root ij a = move K ij a :=
  (std K h).image ij a

theorem lift (K : Type u) [Field K] (σ : Equiv.Perm N) :
    ∃ (g : SpecialLinearGroup N K) (f : N → Kˣ), Weights (std K h) g σ f :=
  SL.signed K σ

theorem conjugate (w : Weights (std K h) g σ f) (ij : i ≠ j) (a : K) :
    MulAut.conj g (move K ij a) = move K (σ.injective.ne ij) ((f i : K)*a/(f j : K)) := by
  exact SL.Signed.move (g := g) (σ := σ) (c := f) w ij a

theorem advance (w : Weights (std K h) g σ f) (m : g ∈ H) (ij : i ≠ j) {a : K}
    (r : move K ij a ∈ H) :
    move K (σ.injective.ne ij) ((f i : K)*a/(f j : K)) ∈ H := by
  rw [←conjugate h w ij a,MulAut.conj_apply]
  exact H.mul_mem (H.mul_mem m r) (H.inv_mem m)

end QIso.Supplement.LinearPair
