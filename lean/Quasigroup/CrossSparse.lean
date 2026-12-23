import Quasigroup.CrossBox

/-! Disjoint blocks commute and commute with shears whose two
indices avoid the block. Products of rows in a spare direction vanish. -/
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

theorem commute_nil (a : off g * off h = 0) (b : off h * off g = 0) :
    Commute g h := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,off_add g,off_add h]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,a,b]
  abel

theorem Inside.product (d : Inside S g) (e : Inside T h) (a : Disjoint S T) :
    off g * off h = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases m : k ∈ S
  · rw [e.avoid_row (Set.disjoint_left.mp a m) _,mul_zero]
  rw [d.avoid_col m _,zero_mul]

theorem Inside.commute (d : Inside S g) (e : Inside T h) (a : Disjoint S T) :
    Commute g h := commute_nil (d.product e a) (e.product d a.symm)

theorem Inside.zero_right (d : Inside S g) (q : o ∉ S) (x : N) :
    off g * single o x 1 = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  by_cases e : j = x
  · subst j
    rw [mul_single_apply_same,d.avoid_col q _,zero_mul]
  exact mul_single_apply_of_ne _ _ _ _ _ e _

theorem Inside.zero_left (d : Inside S g) (q : i ∉ S) (o : N) :
    single o i 1 * off g = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  by_cases e : i = o
  · subst i
    rw [single_mul_apply_same,d.avoid_row q _,mul_zero]
  exact single_mul_apply_of_ne _ _ _ _ _ e _

theorem off_move (e : i ≠ j) (c : K) : off (move K e c) = single i j c := by
  rw [off,move]
  exact add_sub_cancel_left _ _

theorem Inside.skip (d : Inside S g) (n : o ∉ S) (m : i ∉ S) (e : o ≠ i) :
    Commute g (move K e 1) := by
  apply commute_nil
  · rw [off_move,d.zero_right n]
  rw [off_move,d.zero_left m]

end QIso.Cross
