import Quasigroup.CutAssemble
import Quasigroup.CutPaid

/-! Charge trimming only to the chosen representative of a live row. Even a discarded representative and a dropped primitive block never pay the dimension term twice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable [Finite W] (H : Subgroup W) {I : Type w} (B : I → Block.{v,v} H m)
  (s : Separates B) {J : Finset I} (e : Choice (read B) J)
  {Y : J → Type z} [∀ i, Group (Y i)] (A : ∀ i : J, Section (B i.val).R (Y i))

variable [Fintype I] {p l c k d v : ℕ} {a : I → ℕ}

omit [Fintype I] in
include e in
theorem nonzero (j : J) : (B j.val).R ≠ ⊥ := by
  intro h
  haveI : Subsingleton (B j.val).R := by
    rw [h]
    infer_instance
  apply e.live j j.property
  apply top_unique
  exact fun _ _ => mem_center_iff.mpr fun _ => Subsingleton.elim _ _

omit [Fintype I] in
theorem combine {T : Type*} [Fintype T] {J : Finset T}
    (a b : T → ℕ) (f : J → ℕ) (base : ∀ i, a i ≤ b i)
    (trim : ∀ i : J, a i.val * f i ≤ b i.val) :
    (∏ i, a i) * (∏ j, f j) ≤ ∏ i, b i := by
  rw [←Finset.prod_sdiff (Finset.subset_univ J) (f := a),
    ←Finset.prod_sdiff (Finset.subset_univ J) (f := b),mul_assoc]
  apply Nat.mul_le_mul (Finset.prod_le_prod' (fun i _ => base i))
  rw [Finset.prod_subtype J (fun i => Iff.rfl) a,Finset.prod_subtype J (fun i => Iff.rfl) b,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun j _ => trim j

include e in
theorem aggregate (pos : 0 < p) (rows : ∀ i, Block.Paid p l c (a i) (B i))
    (trim : ∀ j : J, (A j).domain.index ≤ p^((l+v)*a j.val)) :
    (∏ i, price B i) * (∏ j : J, (A j).domain.index) ≤ p^((l+c+v)*∑ i, a i) := by
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  refine combine _ _ _ (fun i => ((rows i).bound pos).trans
    (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))) ?_
  intro j
  have h := Nat.mul_le_mul ((rows j.val).kept (nonzero H B e j)) (trim j)
  rw [←pow_add,←add_mul,show c+(l+v) = l+c+v by omega] at h
  exact h

variable (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker)

theorem total (pos : 0 < p) (volume : ∑ i, a i ≤ d) (perm : H.index ≤ p^(k*d))
    (rows : ∀ i, Block.Paid p l c (a i) (B i))
    (trim : ∀ j : J, (A j).domain.index ≤ p^((l+v)*a j.val)) :
    (through_flag H B s e A f onto ok).domain.index ≤ p^((k+(l+c+v))*d) := by
  apply (flag_price H B s e A f onto ok).trans
  rw [mul_assoc,add_mul,pow_add]
  exact Nat.mul_le_mul perm ((aggregate H B e A pos rows trim).trans
    (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left _ volume)))

end QIso.Cut

