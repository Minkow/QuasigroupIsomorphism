import Quasigroup.FiniteNorm
import Quasigroup.IntrinsicPresentation

/-! Finite-field simultaneous form and vector transport. The group
returned is the full source group. Computing presentations and bases
efficiently is separate from the abstract reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap DirectRadical FiniteNorm
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [Finite V] {ι : Type w}

theorem finite_subring (A : Subring (End k V)) : Finite ↥A :=
  Finite.of_injective (fun x : A => (x.val : V → V)) (fun _ _ h =>
    Subtype.ext (LinearMap.ext (congrFun h)))

omit [Finite V] in
theorem subring_char (A : Subring (End k V)) (p : ℕ) [CharP k p] (x : A) : p • x = 0 := by
  apply Subtype.ext
  change A.subtype (p • x) = A.subtype 0
  rw [map_nsmul,map_zero]
  ext v
  rw [LinearMap.smul_apply,← Nat.cast_smul_eq_nsmul k,CharP.cast_eq_zero,zero_smul]
  rfl

abbrev FirstNorm (R : Type*) [Ring R] [StarRing R] [Finite R] :=
  ∀ h : R, star h = h → IsUnit h → Residue h

namespace Pairing
variable [FiniteDimensional k V] (F : Pairing k V) (A B : Forms k V ι)

abbrev input (p : ℕ) :=
  letI := F.adjoint
  let E := central (F.encode A)
  letI : Finite ↥E := finite_subring E
  FirstNorm E × Requests E p

def reduce (p : ℕ) [Fact p.Prime] [CharP k p] (d : F.input A p) : F.Result A B := by
  letI := F.adjoint
  let E := central (F.encode A)
  letI : Finite ↥E := finite_subring E
  letI : Finite ↥(F.testAlgebra A B) := finite_subring _
  let D := DirectRadical.prime ↥(F.testAlgebra A B) p (subring_char _ p)
  refine F.by_ranks A B D.proj D.surj D.nil ?_
  intro a h
  exact prepare (subring_char E p) d.2 (target h)
    (d.1 (target h) (self_adjoint h) (target_unit h))

end Pairing

namespace Vector
open Pairing Glue
variable [FiniteDimensional k V] [Finite k] {σ : Type t}
    (F : Pairing k V) (A B : Forms k V ι) (v w : σ → V)

def finite (p : ℕ) [Fact p.Prime] [CharP k p]
    (d : (wide F).input (decorate F A v) p) :
    {r : Reply (End k V)ˣ // r.Correct (actual F A B v w)} :=
  extract F A B v w ((wide F).reduce _ (decorate F B w) p d)

end Vector
end QIso.Congruence
