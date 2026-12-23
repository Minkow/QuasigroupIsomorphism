import Quasigroup.RetainedCoset

/-! The set of lifts surviving the base projections is a possibly
empty coset. This step retains the full independent product. -/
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

namespace Extension.Tests
variable (B)

def projected : Set H := {g | ∀ j, ∃ h, π h = π g ∧ B.ok h j}

theorem necessary (g : H) (h : ∀ j, B.ok g j) : g ∈ B.projected :=
  fun j => ⟨g,rfl,h j⟩

theorem projected_base {g h : H} (e : π g = π h) : g ∈ B.projected ↔ h ∈ B.projected := by
  simp only [projected,Set.mem_setOf_eq,e]

theorem closed : Consistency.Closed B.projected := by
  intro p hp q hq r hr j
  obtain ⟨l,e⟩ := (B.perm q).surjective (B.perm r j)
  obtain ⟨a,ha,xa⟩ := hp l
  obtain ⟨b,hb,xb⟩ := hq l
  obtain ⟨c,hc,xc⟩ := hr j
  exact ⟨a*b⁻¹*c,by rw [map_mul,map_mul,map_inv,ha,hb,hc,map_mul,map_mul,map_inv],
    B.merge _ _ _ l j (by rwa [B.base hb,B.base hc]) xa xb xc⟩

end Extension.Tests

namespace Local
variable (m : Local D B A)
include m

theorem project (ok : B.projected.Nonempty) :
    ∃ s : Restriction D B (fun i => MonoidHom.id (K i)),
      B.projected = coset s.r s.W ∧ Model s.smaller s.child A := by
  have ker (g : H) (h : g ∈ B.projected) (x : ∀ i, K i) :
      g*D.shift x ∈ B.projected ↔ ∃ y, product (fun i => MonoidHom.id (K i)) y = x := by
    have e : π (g*D.shift x) = π g := by rw [map_mul,D.projected,mul_one]
    exact ⟨fun _ => ⟨x,rfl⟩,fun _ => (B.projected_base e).mpr h⟩
  obtain ⟨s,e⟩ := Restriction.retain B.closed B.necessary (fun _ => Function.injective_id) ker ok
  refine ⟨s,e,Local.model ?_ ?_⟩
  · intro h j good x
    change B.ok (s.r * (h.val * D.shift x)) j ↔ _
    rw [← mul_assoc]
    exact m _ _ good x
  intro h j
  have valid : s.r*h.val ∈ B.projected := by
    rw [e]
    exact mem_coset.mpr ⟨_,h.property,rfl⟩
  obtain ⟨g,eg,good⟩ := valid j
  obtain ⟨x,rfl⟩ := (D.adjust _ _).mp eg.symm
  exact ⟨x,show B.ok (s.r*(h.val*D.shift x)) j by rwa [← mul_assoc]⟩

end Local
end QIso.Glue.Active
