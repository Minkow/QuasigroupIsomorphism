import Quasigroup.LiftAction

/-! It suffices to transport the kernels of single-coordinate
evaluations. The induced isomorphisms preserve the chosen layers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

open Factors

def factor {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (onto : Function.Surjective f) (le : f.ker ≤ g.ker) :
    B →* C :=
  f.liftOfRightInverseAux _ (Classical.choose_spec onto.hasRightInverse) g le

theorem factored {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (onto : Function.Surjective f) (le : f.ker ≤ g.ker) (x : A) :
    factor f g onto le (f x) = g x :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

theorem identify {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (eq : ∀ a, g a = 1 ↔ f a = 1) : ∃ e : B ≃* C, ∀ a, e (f a) = g a := by
  have le : f.ker ≤ g.ker := fun x h => (eq x).mpr h
  have rev : g.ker ≤ f.ker := fun x h => (eq x).mp h
  refine ⟨MulEquiv.ofBijective (factor f g hf le) ⟨?_,?_⟩,factored f g hf le⟩
  · intro x y
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    rw [factored,factored]
    exact forced_value rev
  intro y
  obtain ⟨a,rfl⟩ := hg y
  exact ⟨_,factored f g hf le a⟩

def Respects := ∀ g i, ∃ k, ∀ x, D.byLift g x i = 1 ↔ x k = 1

variable {D} (m : D.Respects)
include m

theorem Respects.iso (g : H) (i : I) :
    ∃ k, ∃ e : T k ≃* T i, ∀ x, e (x k) = D.byLift g x i := by
  obtain ⟨k,hk⟩ := m g i
  exact ⟨k,identify (Pi.evalMonoidHom T k)
    ((Pi.evalMonoidHom T i).comp (D.byLift g).toMonoidHom) (eval_surj T k)
    ((eval_surj T i).comp (D.byLift g).surjective) hk⟩

theorem Respects.layer (g : H) (i : I) :
    ∃ k, ∀ x, D.byLift g x i ∈ Active.layer T i ↔ x k ∈ Active.layer T k := by
  obtain ⟨k,e,h⟩ := m.iso g i
  refine ⟨k,fun x => ?_⟩
  rw [← h,Active.layer,Active.layer,← Socle.selected_iso (prime T) e,Subgroup.mem_map_equiv,
    e.symm_apply_apply]

end QIso.Glue.Active.Extension
