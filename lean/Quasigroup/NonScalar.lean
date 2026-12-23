import Quasigroup.FieldOrDivisor
import Quasigroup.FullCentralizer

/-! Generate a commutative subalgebra from any element outside
the scalar line. It either yields a divisor or enlarges the field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module CommutativeScan
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A] [Nontrivial A]

def NonScalar (K A : Type*) [Field K] [Ring A] [Algebra K A] :=
  ∃ a : A, a ∉ Set.range (algebraMap K A)

theorem outside {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : A ≃ₐ[K] End K V) (dim : 1 < finrank K V) : NonScalar K A := by
  by_contra n
  unfold NonScalar at n
  push Not at n
  have eqv := LinearEquiv.ofBijective (Algebra.linearMap K A)
    ⟨(algebraMap K A).injective,n⟩
  have eq := (eqv.trans E.toLinearEquiv).finrank_eq
  change finrank K K = finrank K (V →ₗ[K] V) at eq
  rw [finrank_self,finrank_linearMap] at eq
  have h := Nat.mul_le_mul dim dim
  omega

theorem proper [Finite A] (n : NonScalar K A) :
    1 < finrank K A := by
  letI : FiniteDimensional K A := Module.Finite.of_finite
  have pos : 0 < finrank K A := finrank_pos
  by_contra! small
  have e : finrank K K = finrank K A := by rw [finrank_self]; omega
  have surj : Function.Surjective (Algebra.linearMap K A) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp (algebraMap K A).injective
  obtain ⟨a,h⟩ := n
  exact h (surj a)

inductive Alternative (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A] where
  | singular (x : A) (ne : x ≠ 0) (bad : ¬ IsUnit x)
  | extension (L : Type v) [Field L] [Finite L] [Algebra K L]
      (φ : L →ₐ[K] A) (lower : 1 < finrank K L)

variable [Finite K] [Finite A]

def chooseField (n : NonScalar K A) : Alternative K A := by
  let a := n.choose
  let B := Algebra.adjoin K ({a} : Set A)
  letI : CommRing B := Algebra.adjoinCommRingOfComm K (by simp)
  cases CommutativeScan.prime B K with
  | divisor x ne bad =>
    refine .singular (B.val x) ((map_ne_zero_iff B.val Subtype.val_injective).mpr ne) ?_
    exact fun h => bad (reflects (f := B.val.toRingHom.toMonoidHom) Subtype.val_injective h)
  | field all =>
    letI := all.toField
    apply Alternative.extension B B.val
    apply proper
    refine ⟨⟨a,Algebra.self_mem_adjoin_singleton K a⟩,?_⟩
    rintro ⟨c,hc⟩
    exact n.choose_spec ⟨c,congrArg Subtype.val hc⟩

end QIso.CyclicMatrix
