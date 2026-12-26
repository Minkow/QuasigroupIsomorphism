import Supplement.LinearModel.Rectangle

/-!
# The split torus with a fixed coordinate

Use one diagonal entry for the determinant and one to distinguish
scalar cosets. The other entries are arbitrary nonzero scalars.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}
variable {M : Type} [Fintype M] [DecidableEq M]

def tuple (f : M → Kˣ) : M ⊕ Bool → Kˣ
  | .inl i => f i
  | .inr true => (∏ i, f i)⁻¹
  | .inr false => 1

def split (f : M → Kˣ) : SpecialLinearGroup (M ⊕ Bool) K :=
  ⟨diagonal (fun i => (tuple f i : K)),by
    rw [det_diagonal,Fintype.prod_sum_type,Fintype.prod_bool]
    simp [tuple]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => (f i).ne_zero))⟩

theorem split_inj : Function.Injective (split (M := M) (K := K)) := by
  intro f g a
  funext i
  apply Units.ext
  have b := congrArg (fun x : SpecialLinearGroup (M ⊕ Bool) K =>
    x.val (.inl i) (.inl i)) a
  simpa [split,tuple] using b

theorem split_comm (f g : M → Kˣ) : Commute (split f) (split g) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul]
  simp [split,diagonal_mul_diagonal,mul_comm]

theorem split_pow [Finite K] (f : M → Kˣ) : split f ^ (Nat.card K - 1) = 1 := by
  letI := Fintype.ofFinite K
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow,SpecialLinearGroup.coe_one,Nat.card_eq_fintype_card]
  change diagonal (fun i => (tuple f i : K)) ^ _ = _
  rw [diagonal_pow,←diagonal_one]
  exact congrArg diagonal (funext fun i =>
    FiniteField.pow_card_sub_one_eq_one _ (tuple f i).ne_zero)

theorem coprime (K : Type u) [Field K] [Finite K] (p : ℕ) [CharP K p] :
    p.Coprime (Nat.card K - 1) := by
  letI := Fintype.ofFinite K
  have d : p ∣ Nat.card K := (CharP.cast_eq_zero_iff K p _).mp
    (by rw [Nat.card_eq_fintype_card,FiniteField.cast_card_eq_zero])
  exact Nat.Coprime.of_dvd_left d
    ((Nat.coprime_self_sub_right Nat.card_pos).mpr (Nat.coprime_one_right _))

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p]
variable [CharP K p]
include p

theorem torus (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤) :
    (Nat.card K - 1) ^ (Fintype.card N - 2) ≤ Nat.card V := by
  let n := Fintype.card N - 2
  let e : Fin n ⊕ Bool ≃ N :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]; omega)
  have a : 5 ≤ Fintype.card (Fin n ⊕ Bool) := by rwa [Fintype.card_congr e]
  have t := family (i := Sum.inr false) (j := Sum.inr false) p
    (Nat.sub_pos_of_lt Finite.one_lt_card) (coprime K p) a
    (proper_reindex proper e) split split_inj
    (by intro f; simp [split,tuple]) split_comm split_pow
  rwa [Nat.card_fun,Nat.card_units,Nat.card_fin] at t

end QIso.Supplement.LinearModel
