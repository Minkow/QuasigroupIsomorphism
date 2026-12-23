import Quasigroup.CountByRoots
import Quasigroup.AbelianCost

/-! The kernel newly acquired by an exact terminal solution.
The old base may itself have an arbitrarily large kernel over the
initial labelled data. Only the additional kernel is identified here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H] {B : Type r} [Group B]
    {π : H →* G}

def after (σ : G →* B) (π : H →* G) (U : Subgroup H) :=
  (σ.comp (π.restrict U)).ker

def forget (σ : G →* B) (π : H →* G) (U : Subgroup H) : after σ π U →* σ.ker :=
  ((π.restrict U).comp (after σ π U).subtype).codRestrict σ.ker fun x => x.property

def includeFresh (σ : G →* B) (π : H →* G) (U : Subgroup H) :
    (forget σ π U).ker →* H :=
  U.subtype.comp ((after σ π U).subtype.comp (forget σ π U).ker.subtype)

theorem fresh_inj (σ : G →* B) (π : H →* G) (U : Subgroup H) :
    Function.Injective (includeFresh σ π U) :=
  fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext e))

theorem fresh_iff (σ : G →* B) (π : H →* G) (U : Subgroup H) (x : H) :
    x ∈ (includeFresh σ π U).range ↔ x ∈ U ∧ π x = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val.val.property,congrArg (fun z : σ.ker => z.val) (MonoidHom.mem_ker.mp y.property)⟩
  rintro ⟨hu,e⟩
  have he : (⟨x,hu⟩ : U) ∈ after σ π U :=
    MonoidHom.mem_ker.mpr (show σ (π x) = 1 by rw [e,map_one])
  exact ⟨⟨⟨_,he⟩,MonoidHom.mem_ker.mpr (Subtype.ext e)⟩,rfl⟩

structure Extension (K : I → Type v) [∀ i, Group (K i)] (π : H →* G) where
  shift : (∀ i, K i) →* H
  inj : Function.Injective shift
  fiber : ∀ g, π g = 1 ↔ ∃ x, shift x = g

namespace Extension
variable (D : Extension K π)

theorem projected (x : ∀ i, K i) : π (D.shift x) = 1 :=
  (D.fiber _).mpr ⟨x,rfl⟩

def TrueKernel (U : Subgroup H) (A : System K strip) :=
  ∀ x, D.shift x ∈ U ↔ A.solution x

variable {D} {A : System K strip} {U : Subgroup H}
    (m : D.TrueKernel U A) (σ : G →* B)

include m in
theorem TrueKernel.range :
    (includeFresh σ π U).range = A.kernel.map D.shift := by
  ext x
  rw [fresh_iff,Subgroup.mem_map]
  constructor
  · rintro ⟨hu,e⟩
    obtain ⟨y,rfl⟩ := (D.fiber _).mp e
    exact ⟨y,(A.member y).mpr ((m y).mp hu),rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨(m y).mpr ((A.member _).mp hy),D.projected _⟩

def TrueKernel.iso : (forget σ π U).ker ≃* A.kernel := by
  let f := includeFresh σ π U
  let g := D.shift.comp A.kernel.subtype
  have e : f.range = g.range := by
    unfold g
    rw [show f.range = _ from m.range σ,MonoidHom.range_comp,Subgroup.range_subtype]
  exact (MonoidHom.ofInjective (f := f) (fresh_inj _ _ _)).trans
    ((MulEquiv.subgroupCongr e).trans (MonoidHom.ofInjective (f := g) (D.inj.comp Subtype.val_injective)).symm)

end Extension
end QIso.Glue.Active
