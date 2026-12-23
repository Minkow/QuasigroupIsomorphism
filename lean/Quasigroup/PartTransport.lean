import Quasigroup.OrthogonalPart

/-! Restricting and adjoining an aligned summand are inverse
operations on isometries that agree on the displayed summand. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

variable {U : Type l} [AddCommGroup U] [Module K U]
    {B : Form K V} {C : Form K W} {H : U → U → K}

def Equivalent (B : Form K V) (C : Form K W) := ∃ f, B.isometry C f

namespace Part
variable (D : Part B H) (E : Part C H)

def aligns (f : V ≃ₗ[K] W) := ∀ a, f (D.put a) = E.put a

theorem map_rest (f : V ≃ₗ[K] W) (iso : B.isometry C f) (fix : D.aligns E f) :
    D.rest.map f.toLinearMap = E.rest := by
  ext w
  obtain ⟨v,rfl⟩ := f.surjective w
  rw [Submodule.mem_map,show (∃ u ∈ D.rest, f.toLinearMap u = f v) ↔ v ∈ D.rest from
    ⟨fun ⟨u,hu,k⟩ => (f.injective k) ▸ hu,fun h => ⟨v,h,rfl⟩⟩,D.orth,E.orth]
  exact forall_congr' (fun a => by rw [← fix a,iso])

def restrict (f : V ≃ₗ[K] W) (iso : B.isometry C f) (fix : D.aligns E f) :
    D.rest ≃ₗ[K] E.rest :=
  f.ofSubmodules _ _ (D.map_rest E f iso fix)

theorem restrict_iso (f : V ≃ₗ[K] W) (iso : B.isometry C f) (fix : D.aligns E f) :
    D.reduced.isometry E.reduced (D.restrict E f iso fix) :=
  fun x y => iso x.val y.val

def adjoin (g : D.rest ≃ₗ[K] E.rest) : V ≃ₗ[K] W :=
  D.split.symm.trans (((LinearEquiv.refl K U).prodCongr g).trans E.split)

theorem apply_split (g : D.rest ≃ₗ[K] E.rest) (a : U) (x : D.rest) :
    D.adjoin E g (D.split (a,x)) = E.split (a,g x) := by
  rw [adjoin,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem restrict_adjoin (g : D.rest ≃ₗ[K] E.rest) (x : D.rest) :
    D.adjoin E g x.val = (g x).val := by
  simpa only [D.apply,E.apply,map_zero,zero_add] using D.apply_split E g 0 x

theorem aligned (g : D.rest ≃ₗ[K] E.rest) : D.aligns E (D.adjoin E g) := by
  intro a
  simpa only [D.apply,E.apply,map_zero,Submodule.coe_zero,add_zero] using D.apply_split E g a 0

theorem extend_iso (g : D.rest ≃ₗ[K] E.rest) (ok : D.reduced.isometry E.reduced g) :
    B.isometry C (D.adjoin E g) := by
  intro x y
  obtain ⟨⟨a,u⟩,rfl⟩ := D.split.surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := D.split.surjective y
  rw [D.apply_split,D.apply_split,D.separate,E.separate,ok]

theorem back_again (f : V ≃ₗ[K] W) (iso : B.isometry C f) (fix : D.aligns E f) :
    D.adjoin E (D.restrict E f iso fix) = f := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨⟨a,u⟩,rfl⟩ := D.split.surjective v
  rw [D.apply_split,E.apply,D.apply,map_add,fix]
  rfl

theorem equivalence :
    (∃ f, B.isometry C f ∧ D.aligns E f) ↔ Equivalent D.reduced E.reduced :=
  ⟨fun ⟨f,h,t⟩ => ⟨_,D.restrict_iso E f h t⟩,
    fun ⟨g,h⟩ => ⟨_,D.extend_iso E g h,D.aligned E g⟩⟩

end Part
end QIso.Sesqui
