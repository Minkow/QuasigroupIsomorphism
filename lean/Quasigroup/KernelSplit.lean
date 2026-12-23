import Quasigroup.LayerTree
import Quasigroup.PrefixCost

/-! At a proper split the homogeneous kernel maps into the coarse
one. Its kernel is the fine one. Surjectivity onto coarse solutions
is not required and in general would be the wrong hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

namespace System
variable (A : System K strip)

variable {M : I → Type t} [∀ i, Group (M i)]

def fromRegion (f : ∀ i, M i →* K i) : (A.region f).kernel →* A.kernel :=
  ((product f).comp (A.region f).kernel.subtype).codRestrict A.kernel fun x =>
    (A.member _).mpr (((A.region f).member _).mp x.property)

def toCoarse (f : ∀ i, K i →* M i) : A.kernel →* (A.coarse f).kernel :=
  ((product f).comp A.kernel.subtype).codRestrict (A.coarse f).kernel fun x =>
    ((A.coarse f).member _).mpr (A.project_solution f ((A.member _).mp x.property))

theorem cut_surjective : Function.Surjective (A.fromRegion A.emb) := by
  intro x
  obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp (A.cut_exact.symm ▸ x.property :
    x.val ∈ A.cut.kernel.map (product A.emb))
  exact ⟨⟨_,hy⟩,Subtype.ext e⟩

theorem lower_iff (x : A.kernel) : x ∈ (A.toCoarse (π K)).ker ↔
    ∀ i, x.val i ∈ layer K i := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  change product (π K) x.val = 1 ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← show (π K i).ker = layer K i from ker i]
  rfl

def fineMap : (A.region (incl K)).kernel →* (A.toCoarse (π K)).ker :=
  (A.fromRegion (incl K)).codRestrict _ fun x =>
    (A.lower_iff _).mpr (fun i => (x.val i).property)

theorem fine_surjective : Function.Surjective A.fineMap := by
  intro x
  let z : ∀ i, lower K i := fun i => ⟨x.val.val i,(A.lower_iff _).mp x.property i⟩
  have hz : z ∈ (A.region (incl K)).kernel :=
    ((A.region _).member _).mpr ((A.member _).mp x.val.property)
  exact ⟨⟨z,hz⟩,rfl⟩

variable [Finite I] [∀ i, Finite (K i)]

theorem cut_mass : xi A.kernel ≤ xi A.cut.kernel :=
  xi_quotient _ A.cut_surjective

theorem split_mass : xi A.kernel ≤
    xi (A.region (incl K)).kernel + xi (A.coarse (π K)).kernel :=
  (xi_le_extension (A.toCoarse (π K))).trans
    (add_le_add (xi_quotient _ A.fine_surjective) le_rfl)

end System
end QIso.Glue.Active
