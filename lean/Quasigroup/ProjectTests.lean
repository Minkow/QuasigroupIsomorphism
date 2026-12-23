import Quasigroup.TestModel

/-! Reading a cross-table comparison from its projected coset.
One legal comparison per generator suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

variable {J : Type w} (B : Tests π J)

namespace Tests

def image : Set G := {b | ∃ h, π h = b ∧ ∀ j, B.ok h j}

theorem image_eq {r : H} (hr : ∀ j, B.ok r j) :
    B.image = coset (π r) (B.source.map π) := by
  ext b
  constructor
  · rintro ⟨h,rfl,hh⟩
    exact Subgroup.mem_map.mpr ⟨r⁻¹*h,(B.translate hr h).mp hh,by rw [map_mul,map_inv]⟩
  intro h
  obtain ⟨x,hx,e⟩ := mem_coset.mp h
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨r*y,(map_mul _ _ _).trans e,(B.translate hr _).mpr (mem_coset.mpr ⟨_,hy,rfl⟩)⟩

theorem source_eq {S : Set G} {b : G} (eq : B.image = coset b (Subgroup.closure S))
    {r : H} (hr : ∀ j, B.ok r j) (base : π r = b) :
    Subgroup.closure S = B.source.map π := by
  have e := (B.image_eq hr).symm.trans eq
  rw [base] at e
  ext x
  have h : b*x ∈ coset b (B.source.map π) ↔ b*x ∈ coset b (Subgroup.closure S) := by rw [e]
  simpa only [coset,Set.mem_setOf_eq,inv_mul_cancel_left] using h.symm

theorem compare_lifts {S : Set G} {b : G} (eq : B.image = coset b (Subgroup.closure S)) :
    ∃ (r : H) (f : ↥S → H), π r = b ∧ (∀ j, B.ok r j) ∧
      (∀ s, π (f s) = b*s.val ∧ ∀ j, B.ok (f s) j) ∧
      Set.range (fun s => r⁻¹*f s) ⊆ B.source ∧
      Subgroup.closure (π '' Set.range (fun s => r⁻¹*f s)) = B.source.map π := by
  have mem : b ∈ B.image := by
    rw [eq]
    exact mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one b⟩
  obtain ⟨r,hr,ok⟩ := mem
  have step (s : ↥S) : b*s.val ∈ B.image := by
    rw [eq]
    exact mem_coset.mpr ⟨_,Subgroup.subset_closure s.property,rfl⟩
  choose f base good using (show ∀ s : ↥S, ∃ h, π h = b*s.val ∧ ∀ j, B.ok h j from step)
  refine ⟨r,f,hr,ok,fun s => ⟨base s,good s⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (B.translate ok _).mp (good s)
  have e : π '' Set.range (fun s => r⁻¹*f s) = S := by
    rw [← Set.range_comp]
    have fwd : π ∘ (fun s => r⁻¹*f s) = fun s : ↥S => s.val := by
      funext s
      rw [Function.comp_apply,map_mul,map_inv,hr,base,inv_mul_cancel_left]
    rw [fwd]
    exact Set.ext fun x => ⟨fun ⟨y,e⟩ => e ▸ y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [e,B.source_eq eq ok hr]

end Tests
end QIso.Glue.Active.Extension
