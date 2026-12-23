import Quasigroup.FiniteForms
import Quasigroup.OrbitNorm

/-! On the actual commutant, use its defining faithful action to
supply every affine lift. Only semisimple norm transport remains
as an algebraic input to this reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap DirectRadical FiniteNorm
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [Finite V] {ι : Type w}

variable [FiniteDimensional k V] [Finite k]

omit [Finite V] [Finite k] in
abbrev matrixAction (E : Subring (End k V)) :=
  (LinearMap.toMatrixAlgEquiv (finBasis k V)).toAlgHom.toRingHom.comp E.subtype

omit [Finite V] [Finite k] in
theorem matrixAction_injective (E : Subring (End k V)) :
    Function.Injective (matrixAction E) :=
  (LinearMap.toMatrixAlgEquiv (finBasis k V)).injective.comp Subtype.val_injective

namespace Pairing
variable (F : Pairing k V) (A B : Forms k V ι)

abbrev firstOnly :=
  letI := F.adjoint
  let E := central (F.encode A)
  letI : Finite ↥E := finite_subring E
  FirstNorm E

def at_source (p : ℕ) (d : F.firstOnly A) : F.input A p := by
  letI := F.adjoint
  let E := central (F.encode A)
  letI : Finite ↥E := finite_subring E
  exact ⟨d,supply (matrixAction E) (matrixAction_injective E) p⟩

def acted (p : ℕ) [Fact p.Prime] [CharP k p] (d : F.firstOnly A) : F.Result A B :=
  F.reduce A B p (F.at_source A p d)

end Pairing

namespace Vector
open Pairing Glue
variable {σ : Type t} (F : Pairing k V) (A B : Forms k V ι) (v w : σ → V)

def acted (p : ℕ) [Fact p.Prime] [CharP k p]
    (d : (wide F).firstOnly (decorate F A v)) :
    {r : Reply (End k V)ˣ // r.Correct (actual F A B v w)} :=
  extract F A B v w ((wide F).acted _ (decorate F B w) p d)

end Vector
end QIso.Congruence
