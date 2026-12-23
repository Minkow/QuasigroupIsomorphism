import Quasigroup.DetectorWitness

/-! A universal elementary quotient, realized as the image of simultaneous evaluation on all additive characters. Its order is at most the order of the group itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

namespace Elementary
variable {Q : Type j} [Group Q]

abbrev Tests (p : ℕ) (Q : Type j) [Group Q] := {f : Q → ZMod p // Homogeneous f}

def eval (p : ℕ) (u : Q) (f : Tests p Q) := f.val u

theorem eval_add (p : ℕ) (u v : Q) : eval p (u*v) = eval p u + eval p v :=
  funext fun f => f.property u v

theorem eval_zero (p : ℕ) (Q : Type j) [Group Q] : eval p (1 : Q) = 0 := by
  have h := eval_add p (1 : Q) 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem eval_inv (p : ℕ) (u : Q) : eval p u⁻¹ = -eval p u := by
  apply eq_neg_of_add_eq_zero_right
  rw [←eval_add,mul_inv_cancel,eval_zero]

def image (p : ℕ) (Q : Type j) [Group Q] : AddSubgroup (Tests p Q → ZMod p) where
  carrier := Set.range (eval p)
  zero_mem' := ⟨1,eval_zero _ _⟩
  add_mem' := by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨_,eval_add p u v⟩
  neg_mem' := by rintro _ ⟨u,rfl⟩; exact ⟨_,eval_inv p u⟩

abbrev Quot (p : ℕ) (Q : Type j) [Group Q] := ↥((image p Q).toZModSubmodule p)

def point (p : ℕ) (u : Q) : Quot p Q := ⟨eval p u,u,rfl⟩

theorem add (p : ℕ) (u v : Q) : point p (u*v) = point p u + point p v :=
  Subtype.ext (eval_add p u v)

theorem onto (p : ℕ) (Q : Type j) [Group Q] : Function.Surjective (point p (Q := Q)) := by
  rintro ⟨x,u,h⟩
  exact ⟨u,Subtype.ext h⟩

def pick (a : Quot p Q) := (onto p Q a).choose

omit [Fact p.Prime] in
theorem right (a : Quot p Q) : point p (pick a) = a := (onto p Q a).choose_spec

omit [Fact p.Prime] in
theorem read {u v : Q} (f : Q → ZMod p) (law : Homogeneous f)
    (eq : point p u = point p v) : f u = f v :=
  congrFun (congrArg Subtype.val eq) ⟨f,law⟩

theorem size [Finite Q] (p : ℕ) : Nat.card (Quot p Q) ≤ Nat.card Q :=
  Nat.card_le_card_of_surjective _ (onto p Q)

end Elementary

end QIso.Detector

