import Quasigroup.CentralIsomorphism
import Quasigroup.RegularAlgorithm

/-! Compute the presentation required by the two quotient steps.
The structure theorem is eliminated inside Prop, and supplies no
entries, idempotents, bases or field coordinates to the construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open CentralSplit MatrixCenter
universe u v
variable (R : Type u) [Ring R] [Finite R]

abbrev Semi (R : Type u) [Ring R] := R ⧸ Ring.jacobson R

theorem shaped : Nonempty (Shape (Semi R)) := by
  obtain ⟨D⟩ := present R
  exact ⟨⟨D.count,D.K,D.fields,D.size,D.positive,D.eqv⟩⟩

def fromIdeal (F : Type v) [Field F] [Finite F] [Algebra F R] (U : Ideal R)
    [U.IsTwoSided] (eq : U = Ring.jacobson R) : Presentation R := by
  letI : Finite (R ⧸ U) := Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have h : Nonempty (Shape (R ⧸ U)) := by subst U; exact shaped R
  let I := Parts F (R ⧸ U)
  let e := Fintype.equivFin (Parts F (R ⧸ U))
  let S (i : I) := algebraAt F i
  let J i := blocks F h i
  refine ⟨Fintype.card I,fun j => Z (S (e.symm j)),fun j => (J (e.symm j)).size,
    fun j => (J (e.symm j)).center.toField,fun _ => inferInstance,
    fun j => ⟨(J (e.symm j)).model.1.ne'⟩,?_⟩
  refine (Ideal.quotEquivOfEq eq.symm).trans ?_
  exact (blockModels F h).trans
    (RingEquiv.piCongrLeft' (fun i : I => Mat (Z (S i)) (J i).size) e)

section Numerics
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R] [FiniteDimensional (ZMod p) R]

omit [Finite R] in
def computedIdeal : Ideal R where
  carrier := {x | x ∈ result p R}
  zero_mem' := (result p R).zero_mem
  add_mem' := (result p R).add_mem
  smul_mem' a x h :=
    (regular_kernel (p := p) _).mpr
      (Ideal.mul_mem_left _ a ((regular_kernel (p := p) x).mp h))

omit [Finite R] in
theorem computed_eq : computedIdeal R p = Ring.jacobson R :=
  Ideal.ext (regular_kernel (p := p))

omit [Finite R] in
instance twoSided : (computedIdeal R p).IsTwoSided := by
  rw [computed_eq]
  infer_instance

def scan : Presentation R :=
  fromIdeal R (ZMod p) (computedIdeal R p) (computed_eq R p)

theorem scanned :
    Function.Surjective (scan R p).π ∧ (∀ x, (scan R p).π x = 0 ↔ x ∈ result p R) ∧
    count (regular p R) (Nat.log p (rank p R)+1) ≤
      (Nat.log p (rank p R)+1) * (rank p R)^2 :=
  ⟨(scan R p).onto,certificate (scan R p),calls⟩

end Numerics

def prime (p : ℕ) [Fact p.Prime] (char : ∀ x : R, p • x = 0) : Presentation R := by
  have h : (p:R) = 0 := by
    simpa only [← Nat.cast_smul_eq_nsmul R,smul_eq_mul,mul_one] using char 1
  letI := ZMod.algebra' R (ringChar R) (ringChar.dvd h)
  letI : FiniteDimensional (ZMod p) R := Module.Finite.of_finite
  exact scan R p

end QIso.DirectRadical
