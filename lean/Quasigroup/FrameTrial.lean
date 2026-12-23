import Quasigroup.FrameBlocks
import Mathlib.SetTheory.Cardinal.Finite

/-! Independent choices in different matrix factors. The fields
and the dimensions are allowed to vary across the factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module Finset
universe u v w s r t

structure Trial where
  k : Type u
  [field : Field k]
  [finite : Finite k]
  V : Type v
  [group : AddCommGroup V]
  [module : Module k V]
  [dim : FiniteDimensional k V]
  F : Type w
  [add : AddCommGroup F]
  [vectors : Module k F]
  [small_dim : FiniteDimensional k F]
  frame : Pair k F V
  valid : Valid frame
  spare : finrank k F < finrank k V

attribute [instance] Trial.field Trial.finite Trial.group Trial.module Trial.dim
  Trial.add Trial.vectors Trial.small_dim

namespace Trial
variable (D : Trial.{u,v,w})

abbrev Space := Pair D.k D.F D.V
def special (x : D.Space) := move D.valid D.spare x

theorem det (x : D.Space) : LinearEquiv.det (D.special x) = 1 :=
  special_move _ _ _

def sample : Fintype D.Space :=
  @Fintype.ofFinite _ (finite_space D.k _)

structure Requirement (D : Trial.{u,v,w}) where
  A : Submodule D.k D.V
  B : Submodule D.k D.V
  room : finrank D.k D.F + finrank D.k A ≤ finrank D.k B

namespace Requirement
variable {D} (Q : D.Requirement)

def good (x : D.Space) := Covers Q.A Q.B D.frame (D.special x)
def charge := Nat.card D.k ^ cost D.F Q.A Q.B

theorem chance : Nat.card D.Space ≤ Q.charge * Nat.card {x // Q.good x} := by
  change Nat.card D.Space ≤ Q.charge * Nat.card ↥({x | Q.good x} : Set D.Space)
  rw [Nat.card_coe_set_eq]
  exact fraction Q.room D.valid D.spare

theorem price {d c e : ℕ} (order : Nat.card D.k ≤ 2^d)
    (support : finrank D.k Q.A + finrank D.k (D.V ⧸ Q.B) ≤ c)
    (width : finrank D.k D.F ≤ e) :
    Q.charge ≤ 2^(d * (e * (c + 2*e))) := by
  unfold charge cost
  rw [pow_mul 2 d]
  exact (Nat.pow_le_pow_left order _).trans (Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul width (Nat.add_le_add support (Nat.mul_le_mul_left 2 width))))

end Requirement
end Trial

variable {T : Type s} [Fintype T] (D : T → Trial.{u,v,w})

abbrev Sample := ∀ t, (D t).Space
abbrev Wish := ∀ t, (D t).Requirement

def distribution : Fintype (Sample D) := by
  letI : ∀ t, Fintype (D t).Space := fun t => (D t).sample
  infer_instance

variable {D}
def good (Q : Wish D) (x : Sample D) := ∀ t, (Q t).good (x t)
def charge (Q : Wish D) := ∏ t, (Q t).charge

theorem chance (Q : Wish D) :
    Nat.card (Sample D) ≤ charge Q * Nat.card {x // good Q x} := by
  let χ : (∀ t, {x // (Q t).good x}) ≃ {x // good Q x} :=
    { toFun := fun r => ⟨fun t => (r t).val,fun t => (r t).property⟩
      invFun := fun x t => ⟨x.val t,x.property t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr χ.symm,Sample,Nat.card_pi,Nat.card_pi,charge,← prod_mul_distrib]
  exact prod_le_prod' fun t _ => (Q t).chance

theorem bound (Q : Wish D) {b : ℕ} (price : T → ℕ)
    (each : ∀ t, (Q t).charge ≤ 2^(price t)) (total : ∑ t, price t ≤ b) :
    charge Q ≤ 2^b := by
  refine (prod_le_prod' (s := univ) (fun t _ => each t)).trans ?_
  rw [prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by decide) total

end QIso.Glue.Frame
