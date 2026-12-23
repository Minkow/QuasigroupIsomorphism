import Quasigroup.RestrictedMotion
import Quasigroup.ProjectBase

/-! Requiring each endpoint separately in every row gives a coset,
even before the endpoint groups are simple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace Extension
variable (D B)

def unaryTest : Set H := {g | ∀ i j, ∃ h, B.ok h j ∧ D.same i g h}

theorem unary_contains (g : H) (hg : ∀ j, B.ok g j) : g ∈ D.unaryTest B :=
  fun _ j => ⟨g,hg j,1,by rw [map_one,mul_one],rfl⟩

theorem perm_fixed (g : H) (x : ∀ i, K i) : B.perm (g*D.shift x) = B.perm g :=
  B.base (by rw [map_mul,D.projected,mul_one])

theorem unary_closed (m : D.Respects) : Consistency.Closed (D.unaryTest B) := by
  intro p hp q hq r hr i j
  obtain ⟨k,hk⟩ := m (r⁻¹*q) i
  obtain ⟨l,e⟩ := (B.perm q).surjective (B.perm r j)
  obtain ⟨_,a,x,rfl,hx⟩ := hp k l
  obtain ⟨_,b,y,rfl,hy⟩ := hq k l
  obtain ⟨_,c,z,rfl,hz⟩ := hr i j
  have ok := B.merge _ _ _ l j (by rwa [D.perm_fixed,D.perm_fixed]) a b c
  refine ⟨_,ok,D.byLift (r⁻¹*q) (x*y⁻¹) * z,?_,?_⟩
  · rw [map_mul,D.conjugate,map_mul,map_inv]
    group
  rw [Pi.mul_apply,hz,mul_one,hk,Pi.mul_apply,Pi.inv_apply,hx,hy,inv_one,one_mul]

theorem unary_iff (g : H) :
    g ∈ D.unaryTest B ↔ ∀ i j, ∃ y, B.ok (g*D.shift y) j ∧ y i = 1 := by
  constructor
  · intro t i j
    obtain ⟨_,h,x,rfl,e⟩ := t i j
    exact ⟨x,h,e⟩
  intro t i j
  obtain ⟨x,h,e⟩ := t i j
  exact ⟨_,h,x,rfl,e⟩

end Extension
end QIso.Glue.Active
