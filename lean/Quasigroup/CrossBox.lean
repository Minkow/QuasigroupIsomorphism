import Quasigroup.CrossNormal

/-! Block support is stable under inversion. A nonidentity
special linear block needs at least two coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

def off (g : SL) := g.val - 1

def Inside (S : Set N) (g : SL) : Prop :=
  ∀ i j, off g i j ≠ 0 → i ∈ S ∧ j ∈ S

theorem off_add (g : SL) : g.val = 1 + off g := (add_sub_cancel _ _).symm

theorem off_element (g : SL) (z : g ≠ 1) : ∃ i j, off g i j ≠ 0 := by
  by_contra! e
  exact z (Subtype.ext (sub_eq_zero.mp (Matrix.ext e : off g = 0)))

theorem Inside.avoid_row (d : Inside S g) (q : i ∉ S) (j : N) :
    off g i j = 0 := Classical.byContradiction fun n => q (d i j n).1

theorem Inside.avoid_col (d : Inside S g) (q : j ∉ S) (i : N) :
    off g i j = 0 := Classical.byContradiction fun n => q (d i j n).2

theorem Inside.inv (d : Inside S g) : Inside S g⁻¹ := by
  intro a b h
  apply And.intro
  · by_contra m
    have e : off g * (g⁻¹).val = -off g⁻¹ := by
      rw [off,off,Matrix.sub_mul,←SpecialLinearGroup.coe_mul,mul_inv_cancel,
        SpecialLinearGroup.coe_one,Matrix.one_mul,neg_sub]
    have t := congrArg (fun X : Matrix N N K => X a b) e
    simp only [Matrix.mul_apply,d.avoid_row m,zero_mul,Finset.sum_const_zero,
      Matrix.neg_apply,eq_comm (a := (0:K)),neg_eq_zero] at t
    exact h t
  by_contra m
  have e : (g⁻¹).val * off g = -off g⁻¹ := by
    rw [off,off,Matrix.mul_sub,←SpecialLinearGroup.coe_mul,inv_mul_cancel,
      SpecialLinearGroup.coe_one,Matrix.mul_one,neg_sub]
  have t := congrArg (fun X : Matrix N N K => X a b) e
  simp only [Matrix.mul_apply,d.avoid_col m,mul_zero,Finset.sum_const_zero,
    Matrix.neg_apply,eq_comm (a := (0:K)),neg_eq_zero] at t
  exact h t

theorem Inside.second (d : Inside S g) (ne : g ≠ 1) (j : N) :
    ∃ v ∈ S, v ≠ j := by
  by_contra! m
  have e (a b) (q : a ≠ j ∨ b ≠ j) : g.val a b = (1 : Matrix N N K) a b := by
    by_contra n
    have t := d a b (by rw [off,Matrix.sub_apply]; exact sub_ne_zero.mpr n)
    exact q.elim (fun r => r (m _ t.1)) (fun r => r (m _ t.2))
  have eq : g.val = diagonal (fun a => g.val a a) := by
    apply Matrix.ext
    intro a b
    by_cases q : a = b
    · subst b; rw [diagonal_apply_eq]
    rw [e _ _ (by by_cases h : a = j; exact Or.inr (fun n => q (h.trans n.symm)); exact Or.inl h),
      one_apply_ne q,diagonal_apply_ne _ q]
  have v := g.property
  rw [eq,det_diagonal,Finset.prod_eq_single j] at v
  · apply ne
    apply Subtype.ext
    rw [eq,SpecialLinearGroup.coe_one,←diagonal_one]
    apply congrArg diagonal
    funext a
    by_cases p : a = j
    · subst a; exact v
    rw [e _ _ (Or.inl p),one_apply_eq]
  · intro a _ u
    rw [e _ _ (Or.inl u),one_apply_eq]
  simp

end QIso.Cross
