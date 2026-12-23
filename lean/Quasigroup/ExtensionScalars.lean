import Quasigroup.MaximalField

/-! The centralizer of a represented field. Its algebra structure
is intrinsic to the input and independent of the matrix model. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module
universe u v w t
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : Type t} [Ring A] [Algebra K A] (φ : L →ₐ[K] A)
    {V : Type w} [AddCommGroup V] [Module K V] (E : A ≃ₐ[K] End K V)

abbrev sub := Subalgebra.centralizer K (Set.range φ)
abbrev Central := ↥(sub φ)

theorem in_sub (a : A) : a ∈ sub φ ↔ ∀ x, φ x * a = a * φ x := by
  rw [sub,Subalgebra.mem_centralizer_iff]
  simp

def restrict : L →ₐ[K] Central φ :=
  φ.codRestrict (sub φ) (fun c => (in_sub φ _).mpr (fun x => by rw [← map_mul,← map_mul,mul_comm]))

def scalars : Algebra L (Central φ) :=
  (restrict φ).toRingHom.toAlgebra' (fun c a => Subtype.ext ((in_sub φ a).mp a.property c))

def onSpace : Module L V := Module.compHom V (action φ E).toRingHom

theorem tower : letI := onSpace φ E; IsScalarTower K L V := by
  letI := onSpace φ E
  apply IsScalarTower.of_algebraMap_smul
  intro c v
  change action φ E (algebraMap K L c) v = c • v
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply]

theorem dimensions [Finite V] [Finite L] :
    letI := onSpace φ E
    finrank K L * finrank L V = finrank K V := by
  letI := onSpace φ E
  letI := tower φ E
  letI : FiniteDimensional L V := Module.Finite.of_finite
  letI : FiniteDimensional K L := Module.Finite.of_finite
  exact finrank_mul_finrank K L V

def read (a : Central φ) : letI := onSpace φ E; End L V := by
  letI := onSpace φ E
  refine ⟨(E a.val).toAddHom,?_⟩
  intro x v
  change E a.val (E (φ x) v) = E (φ x) (E a.val v)
  rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,(in_sub φ a.val).mp a.property]

end QIso.CyclicMatrix
