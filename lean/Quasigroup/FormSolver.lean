import Quasigroup.Prescribed

/-! Complete conditional reduction of simultaneous congruence with
vectors. The two quotient computations concern different rings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap
universe u v w l s t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type w} {J : Type l} {K : J → Type s} {D : J → Type t}
    [∀ i, Field (K i)] [∀ i, AddCommGroup (D i)] [∀ i, Module (K i) (D i)]
    [∀ i, FiniteDimensional (K i) (D i)]

open Filtration

structure NormInput {R : Type u} [Ring R] [StarRing R] (h : R) where
  I : TwoSidedIdeal R
  stable : Stable I
  depth : ℕ
  nil : power I depth = ⊥
  residue : LevelAnswer I stable h 0
  steps : ∀ n < depth, Task I stable n

def NormInput.run {R : Type u} [Ring R] [StarRing R] {h : R}
    (d : NormInput h) (hs : star h = h) : Answer h :=
  normTower _ d.stable _ hs _ d.nil d.residue d.steps

namespace Pairing
open Block
variable [FiniteDimensional k V] (F : Pairing k V) (A B : Forms k V ι)

abbrev testAlgebra :=
  letI := F.adjoint
  algebra (double (F.encode A)) (double (F.encode B))

abbrev needs :=
  letI := F.adjoint
  ∀ (a : (End k V)ˣ) (t : Both (F.encode A) (F.encode B) a),
    NormInput (target t)

def by_ranks (π : F.testAlgebra A B →+* (∀ i, End (K i) (D i)))
    (onto : Function.Surjective π) (nil : ∀ x, π x = 0 → IsNilpotent x)
    (solver : F.needs A B) : F.Result A B := by
  letI := F.adjoint
  let X := F.encode A
  let Y := F.encode B
  have test := rank_test X Y π onto nil
  by_cases ok : ∀ i,
      finrank (K i) (LinearMap.range (π (second (double X) (double Y)) i)) =
      finrank (K i) (LinearMap.range (π (first (double X) (double Y)) i))
  · exact F.solve A B (test.mpr ok) (fun a t => (solver a t).run (self_adjoint t))
  exact ⟨.no,F.fail A B (mt test.mp ok)⟩

end Pairing

namespace Vector
open Pairing Glue
variable [FiniteDimensional k V] {σ : Type*} (F : Pairing k V) (A B : Forms k V ι) (v w : σ → V)

def solve
    (π : (wide F).testAlgebra (decorate F A v) (decorate F B w) →+* (∀ i, End (K i) (D i)))
    (onto : Function.Surjective π) (nil : ∀ x, π x = 0 → IsNilpotent x)
    (solver : (wide F).needs (decorate F A v) (decorate F B w)) :
    {r : Reply (End k V)ˣ // r.Correct (actual F A B v w)} :=
  extract F A B v w ((wide F).by_ranks _ _ π onto nil solver)

end Vector
end QIso.Congruence
