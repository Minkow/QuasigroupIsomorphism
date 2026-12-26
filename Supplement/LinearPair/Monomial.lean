import Quasigroup.SteinbergTurn
import Mathlib.FieldTheory.Finite.Basic

/-!
# Signed permutations in the special linear group

The identity extension lets us reuse the existing root, interchange
and diagonal formulas over any field. Only nonvanishing of the signs
is needed for transporting a full root group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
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
    ∃ (g : SpecialLinearGroup N K) (f : N → Kˣ), Weights (std K h) g σ f := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,fun _ => 1, by intro v i; rw [map_one,one_smul]; simp⟩
  | swap_mul σ i j ij ih =>
    obtain ⟨g,f,w⟩ := ih
    let d := signs i j (1 : Kˣ)
    refine ⟨(std K h).turn ij 1 * g,fun k => d (σ k) * f k,?_⟩
    intro v k
    rw [map_mul,MulAction.mul_smul,Equiv.Perm.mul_apply,(std K h).turn_weight,w,
      Units.val_mul,mul_assoc]

theorem conjugate (w : Weights (std K h) g σ f) (ij : i ≠ j) (a : K) :
    MulAut.conj g (move K ij a) = move K (σ.injective.ne ij) ((f i : K)*a/(f j : K)) := by
  simpa only [root h] using w.lift ij a

theorem advance (w : Weights (std K h) g σ f) (m : g ∈ H) (ij : i ≠ j) {a : K}
    (r : move K ij a ∈ H) :
    move K (σ.injective.ne ij) ((f i : K)*a/(f j : K)) ∈ H := by
  rw [←conjugate h w ij a,MulAut.conj_apply]
  exact H.mul_mem (H.mul_mem m r) (H.inv_mem m)

end QIso.Supplement.LinearPair
