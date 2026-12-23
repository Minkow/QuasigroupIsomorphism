import Quasigroup.CoordinateMotion

/-! The chosen characteristic layer of the product is normal in the
full extension. Its quotient is taken in the actual lift group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {Q : Type w} [Group Q] {q : H →* Q}

def denominator : Subgroup H := (product (Active.π T)).ker.map D.shift

omit [Group Q] in
theorem lower_point (x : ∀ i, T i) (i : I) :
    product (Active.π T) x i = 1 ↔ x i ∈ layer T i := by
  change x i ∈ (Active.π T i).ker ↔ _
  rw [show (Active.π T i).ker = layer T i from ker i]

theorem killed (x : ∀ i, T i) : product (Active.π T) x = 1 ↔ ∀ i, x i ∈ layer T i := by
  rw [funext_iff]
  exact forall_congr' (lower_point x)

theorem denom_iff (x : ∀ i, T i) :
    D.shift x ∈ D.denominator ↔ product (Active.π T) x = 1 := by
  rw [denominator,Subgroup.mem_map]
  exact ⟨fun ⟨y,h,e⟩ => D.inj e ▸ MonoidHom.mem_ker.mp h,fun h => ⟨x,h,rfl⟩⟩

theorem inside : D.denominator ≤ π.ker := by
  rintro _ ⟨x,_,rfl⟩
  exact D.projected x

theorem normal (m : D.Respects) : D.denominator.Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  rw [← D.conjugate,D.denom_iff,killed]
  intro i
  obtain ⟨k,h⟩ := m.layer g i
  exact (h x).mpr ((killed x).mp hx k)

structure LayerQuotient (D : Extension T π) (q : H →* Q) : Prop where
  onto : Function.Surjective q
  kernel : q.ker = D.denominator

theorem quotient (m : D.Respects) : letI := D.normal m
    D.LayerQuotient (QuotientGroup.mk' D.denominator) :=
  letI := D.normal m
  ⟨QuotientGroup.mk'_surjective _,QuotientGroup.ker_mk' _⟩

variable {D} (L : D.LayerQuotient q)
include L

theorem LayerQuotient.kills (x : ∀ i, T i) :
    q (D.shift x) = 1 ↔ product (Active.π T) x = 1 := by
  rw [← MonoidHom.mem_ker,L.kernel,D.denom_iff]

theorem LayerQuotient.kernel_eq (g : H) :
    q g = 1 ↔ ∃ y : ∀ i, lower T i, D.shift (product (incl T) y) = g := by
  rw [← MonoidHom.mem_ker,L.kernel,denominator,mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨fun i => ⟨x i,(killed x).mp h i⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,(killed _).mpr (fun i => (y i).property),rfl⟩

end QIso.Glue.Active.Extension
