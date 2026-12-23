import Quasigroup.ExtensionScalars

/-! The centralizer is the whole endomorphism ring over the larger
field. There are no further equations to impose. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module
universe u v w t
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : Type t} [Ring A] [Algebra K A] (φ : L →ₐ[K] A)
    {V : Type w} [AddCommGroup V] [Module K V] (E : A ≃ₐ[K] End K V)

def centralMap :
    letI := scalars φ
    letI := onSpace φ E
    Central φ →ₐ[L] End L V := by
  letI := scalars φ
  letI := onSpace φ E
  refine { toFun := read φ E, map_one' := ?_, map_mul' := ?_, map_zero' := ?_,
           map_add' := ?_, commutes' := ?_ }
  · apply LinearMap.ext
    intro v
    change E 1 v = v
    rw [map_one,End.one_apply]
  · intro a b
    apply LinearMap.ext
    intro v
    change E (a.val * b.val) v = E a.val (E b.val v)
    rw [map_mul,End.mul_apply]
  · apply LinearMap.ext
    intro v
    change E 0 v = 0
    rw [map_zero,LinearMap.zero_apply]
  · intro a b
    apply LinearMap.ext
    intro v
    change E (a.val + b.val) v = E a.val v + E b.val v
    rw [map_add,LinearMap.add_apply]
  intro c
  apply LinearMap.ext
  intro v
  rw [Algebra.algebraMap_eq_smul_one (A := End L V) c,LinearMap.smul_apply,End.one_apply]
  rfl

def centralModel :
    letI := scalars φ
    letI := onSpace φ E
    Central φ ≃ₐ[L] End L V := by
  letI := scalars φ
  letI := onSpace φ E
  letI := tower φ E
  refine AlgEquiv.ofBijective (centralMap φ E) ⟨?_,?_⟩
  · intro a b e
    exact Subtype.ext (E.injective (LinearMap.ext (fun v => LinearMap.congr_fun e v)))
  intro g
  obtain ⟨a,ha⟩ := E.surjective (g.restrictScalars K)
  have ok : a ∈ sub φ := by
    rw [in_sub]
    intro x
    apply E.injective
    rw [map_mul,map_mul,ha]
    apply LinearMap.ext
    intro v
    exact (map_smul g x v).symm
  exact ⟨⟨a,ok⟩,LinearMap.ext (fun v => LinearMap.congr_fun ha v)⟩

end QIso.CyclicMatrix
