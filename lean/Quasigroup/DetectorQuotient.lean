import Quasigroup.DetectorFunctor
import Quasigroup.DetectorConjugate

/-! Conjugation descends to a prime-field action with no increase in the order bound. The elementary quotient itself supplies the required column. -/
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

variable (T : Marker p H P s)

def action : DistribMulAction H (Quot p P) where
  smul h := push p (turn T h)
  one_smul a := by
    obtain ⟨x,rfl⟩ := onto p P a
    change push p (turn T 1) (point p x) = point p x
    rw [push_point,turn_one]
  mul_smul g h a := by
    obtain ⟨x,rfl⟩ := onto p P a
    change push p (turn T (g*h)) (point p x) = push p (turn T g) (push p (turn T h) (point p x))
    rw [push_point,push_point,push_point,turn_mul]
  smul_add h := push_add p (turn T h)
  smul_zero h := push_zero p (turn T h)

variable [Finite P]

def space : Space.{u,u} p H where
  U := Quot p P
  act := action T
  fin := Finite.of_surjective _ (onto p P)

theorem bound {m : ℕ} (cap : Nat.card P ≤ p^m) :
    Module.finrank (ZMod p) (space T).U ≤ m := by
  letI : Module.Finite (ZMod p) (space T).U := Module.Finite.of_finite
  have h : Nat.card (space T).U ≤ p^m := (size (Q := P) p).trans cap
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

def column : Column p H P (space T).U where
  lift := pick
  add := by
    intro f law x y
    rw [←law]
    apply read f law
    rw [add,right,right,right]
  conj := by
    intro f law h a
    refine ⟨turn T h (pick a),?_,read f law ?_⟩
    · rw [turn_apply,inv_mul_cancel_right]
    exact right (push p (turn T h) a)

theorem detects (f : P → ZMod p) (law : Homogeneous f) {x : P} (h : f x ≠ 0) :
    ∃ a, f ((column T).lift a) ≠ 0 := by
  exact ⟨point p x,(read f law (right (point p x))).trans_ne h⟩

end Elementary

end QIso.Detector

