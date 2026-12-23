import Quasigroup.ResidueEquivalence
import Quasigroup.ActedForms

/-! Algebraic correctness of §9a isometric congruence, including
specified vectors. No norm, affine or decomposition oracle is a
parameter. This construction uses classical choices, and does not
assert a bit running time for computing the answers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module DirectRadical Glue
universe u v w t

def initial (R : Type u) [Ring R] [StarRing R] [Finite R] (p : ℕ) [Fact p.Prime]
    (char : ∀ x : R, p • x = 0) : FirstNorm R :=
  (DirectRadical.prime R p char).start

def represented {R : Type u} [Ring R] [StarRing R] [Finite R] {k : Type v}
    [Field k] [Finite k] {m : ℕ} (ρ : R →+* Matrix (Fin m) (Fin m) k)
    (faithful : Function.Injective ρ) (h : R) : Answer h := by
  by_cases ok : star h = h ∧ IsUnit h
  · letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    have char (x : R) : ringChar k • x = 0 := by
      apply faithful
      rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul k,CharP.cast_eq_zero,zero_smul]
    exact FiniteNorm.lift ρ faithful char h ok.1 (initial R (ringChar k) char h ok.1 ok.2)
  refine ⟨.no,reject.mpr ?_⟩
  rintro ⟨x,rfl⟩
  exact ok ⟨norm_self x,(star x * x).isUnit⟩

open Pairing
variable {k : Type u} [Field k] [Finite k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type w} {σ : Type t}
    (J : Pairing k V) (A B : Forms k V ι)

def simultaneous : J.Result A B := by
  letI : Finite V := Module.finite_of_finite k
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  refine J.acted A B (ringChar k) ?_
  letI := J.adjoint
  let E := central (J.encode A)
  letI : Finite ↥E := finite_subring E
  exact initial E (ringChar k) (subring_char E _)

def isometricCongruence (v w : σ → V) :
    {r : Reply (End k V)ˣ // r.Correct (Vector.actual J A B v w)} :=
  Vector.extract J A B v w (simultaneous (Vector.wide J)
    (Vector.decorate J A v) (Vector.decorate J B w))

theorem isometric_correct (v w : σ → V) (g : (End k V)ˣ) :
    ((∀ x y, J.form (g.val x) (g.val y) = J.form x y) ∧
       (∀ i x y, A i x y = B i (g.val x) (g.val y)) ∧ (∀ j, g.val (v j) = w j)) ↔
     (isometricCongruence J A B v w).val.denotes g := by
  rw [← (isometricCongruence J A B v w).property g]
  exact and_assoc.symm

end QIso.Congruence
