import Supplement.Rotation.Cycle

/-!
# Transport of diagonal sign changes

When the trace has square four, it may be a repeated-root
parameter. A pair of sign changes separates the elementary
matrix without any hypothesis on the size of the prime field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}
variable {g : SpecialLinearGroup N K} {σ : Equiv.Perm N} {f : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)} {a : Kˣ}
open Steinberg

def signs (K : Type v) [Field K] (ij : i ≠ j) :=
  SL.diagonalPair ij (-1 : Kˣ)

theorem entry (ij : i ≠ j) (v : N → K) (l : N) :
    (signs K ij • v) l = (if l = i ∨ l = j then -1 else (1 : K)) * v l := by
  have b : (signs K ij • v) l = (scalars i j (-1 : Kˣ) l : K) * v l :=
    SL.weights ij (-1 : Kˣ) v l
  rw [b]
  by_cases x : l = i
  · simp [scalars,x]
  by_cases y : l = j
  · simp [scalars,y,ij.symm]
  simp [scalars,x,y]

theorem finite_sign [Fintype K] (ij : i ≠ j) :
    signs K ij ^ (Fintype.card K ^ 2) = signs K ij := by
  have e : (signs K ij).val = _root_.Matrix.diagonal (BlockTest.balance i j ((-1 : Kˣ) : K)) :=
    (BlockTest.contains_pair (H := ⊤) (fun _ _ _ _ => trivial) ij
      (-1 : Kˣ).ne_zero).choose_spec.2
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow,e,_root_.Matrix.diagonal_pow]
  congr 1
  funext l
  rw [Pi.pow_apply,sq,pow_mul,FiniteField.pow_card,FiniteField.pow_card]

theorem chain (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    signs K ij * signs K jk = signs K ik := by
  apply Special.columns
  intro s
  funext l
  rw [MulAction.mul_smul,entry,entry,entry]
  by_cases x : l = i
  · simp [x,ij,ik]
  by_cases y : l = j
  · simp [y,ij.symm,jk]
  simp [x,y]

theorem commute {r t : N} (ij : i ≠ j) (rt : r ≠ t) :
    Commute (signs K ij) (signs K rt) := by
  unfold Commute SemiconjBy
  apply Special.columns
  intro s
  funext l
  rw [MulAction.mul_smul,MulAction.mul_smul,entry,entry,entry,entry,mul_left_comm]

theorem shift (w : SL.Signed g σ f) (ij : i ≠ j) :
    g * signs K ij = signs K (σ.injective.ne ij) * g := by
  apply Special.columns
  intro s
  rw [MulAction.mul_smul,MulAction.mul_smul]
  funext l
  obtain ⟨r,rfl⟩ := σ.surjective l
  rw [w,entry,entry,w,mul_left_comm]
  simp only [σ.apply_eq_iff_eq]

theorem advance {r t : N} (w : SL.Signed g σ f) (m : g ∈ H)
    (ij : i ≠ j) (rt : r ≠ t) (p : σ i = r) (q : σ j = t)
    (u : signs K ij ∈ H) : signs K rt ∈ H := by
  subst r t
  rw [←H.mul_mem_cancel_right m,←shift w ij]
  exact H.mul_mem m u

theorem same (ij : i ≠ j) (b : K) :
    Commute (signs K ij) (move K ij b) := by
  have t := SL.Signed.move (SL.weights ij (-1 : Kˣ)) ij b
  simp [Equiv.refl_apply,scalars,ij.symm] at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem flip (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (b : K) :
    MulAut.conj (signs K jk) (move K ij b) = move K ij (-b) := by
  have t := SL.Signed.move (SL.weights jk (-1 : Kˣ)) ij b
  simp [scalars,ij,ik,div_neg] at t
  exact t

end QIso.Supplement.Rotation
