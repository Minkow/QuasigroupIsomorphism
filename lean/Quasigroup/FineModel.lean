import Quasigroup.FineExtension

/-! A single successful coarse comparison fixes the reference for
the next call. Its individual rows can still require different lifts. -/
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

namespace LayerQuotient
variable {D} (L : D.LayerQuotient q)

variable {J : Type r} {strip : J → Finset I} {A : System T strip}
    (B : Tests π J)

abbrev result := (L.tests B).source
abbrev preimage := (L.result B).comap q
variable (a : H)

def fineTests : Tests (finerBase q (L.result B)) J :=
  B.rebase (L.preimage B).subtype (L.agrees _) a

theorem ref (ok : ∀ j, (L.tests B).ok (q a) j) (x : L.preimage B) :
    ∀ j, (L.tests B).ok (q (a*x.val)) j := by
  rw [map_mul]
  exact ((L.tests B).translate ok _).mpr (mem_coset.mpr ⟨_,x.property,rfl⟩)

theorem valid_fine (ok : ∀ j, (L.tests B).ok (q a) j) (x : L.preimage B) (j : J) :
    ∃ y, (L.fineTests B a).ok (x*(L.fine (L.result B)).shift y) j := by
  obtain ⟨u,e,hu⟩ := L.ref B a ok x j
  obtain ⟨y,hy⟩ := (L.kernel_eq ((a*x.val)⁻¹*u)).mp
    (by rw [map_mul,map_inv,e,inv_mul_cancel])
  refine ⟨y,?_⟩
  change B.ok (a * (x.val * D.shift (product (incl T) y))) j
  rwa [← mul_assoc,hy,mul_inv_cancel_left]

theorem model_fine (m : Local D B A) (ok : ∀ j, (L.tests B).ok (q a) j) :
    Model (L.fine (L.result B)) (L.fineTests B a) (A.region (incl T)) :=
  (m.rebase (E := L.fine _) (L.preimage B).subtype (L.agrees _) a (incl T)
    (fun _ => rfl)).model (L.valid_fine B a ok)

theorem solution_fine (ok : ∀ j, (L.tests B).ok (q a) j) (g : H) :
    (∀ j, B.ok g j) ↔
      ∃ x : L.preimage B, a*x.val = g ∧ ∀ j, (L.fineTests B a).ok x j := by
  constructor
  · intro h
    have hx := ((L.tests B).translate ok (q g)).mp (L.retain B g h)
    have d : a⁻¹*g ∈ L.preimage B := by
      rw [preimage,Subgroup.mem_comap,map_mul,map_inv]
      exact hx
    exact ⟨⟨_,d⟩,mul_inv_cancel_left a g,by
      change ∀ j, B.ok (a*(a⁻¹*g)) j
      rwa [mul_inv_cancel_left]⟩
  rintro ⟨x,rfl,h⟩
  exact h

end LayerQuotient
end QIso.Glue.Active.Extension
