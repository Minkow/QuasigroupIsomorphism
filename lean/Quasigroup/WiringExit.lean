import Quasigroup.WiringReflexive
import Quasigroup.WiringFamily

/-! A slot exit in the enlarged table is already a tuple or subspace exit on an original primal or dual type. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

open Thinning Concentration

variable (U : Changes A → Prop)

def images (t : Label I) (e : AddAut (axis A t).V) :=
  ∃ g, U g ∧ e = orientedAction (A t.1) t.2 (g t.1)

def Exit (A : I → Axis.{u}) (d : ℕ) (η ζ : ℝ) (U : Changes A → Prop) :=
  ∃ t : Label I, Images (axis A t).p d η (images A U t) ∨
    Space (axis A t).p d η ζ (images A U t)

theorem module_change {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X]
    {M N : Module (ZMod p) X} {R V : AddAut X → Prop}
    (h : @Images X X _ _ p d _ M M η R) (c : ∀ g, V g → R g) :
    @Images X X _ _ p d _ N N η V := by
  have e : M = N := Module.ext' M N fun k x =>
    @ZMod.map_smul p X X (X →+ X) _ _ _ _ M N (AddMonoidHom.id X) k x
  subst N
  exact Thinning.restrict h c

theorem exits {t : Label I} (h : Concentration.Exit (axis A t).p d η ζ (images A U t)) :
    Exit A d η ζ U := by
  rcases h with (v|v)|v
  · exact ⟨_,Or.inl v⟩
  · obtain ⟨i,_|_⟩ := t
    · refine ⟨(i,true),Or.inl (module_change v ?_)⟩
      rintro _ ⟨g,a,rfl⟩
      exact ⟨_,⟨g,a,rfl⟩,rfl⟩
    refine ⟨(i,false),Or.inl (back (A i) (Thinning.restrict v ?_))⟩
    rintro _ ⟨_,⟨_,⟨g,b,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨g,b,rfl⟩,rfl⟩
  exact ⟨_,Or.inr v⟩

theorem project {A : I → Axis.{u}} {U : Changes A → Prop} {S : Free A a → Prop}
    (h : ExitAt (slots A a) d η ζ S) (c : ∀ g, U g → S (copy A a g)) :
    Exit A d η ζ U := by
  obtain ⟨j,v⟩ := h
  refine exits A U (t := j.1) (v.restrict ?_)
  rintro _ ⟨g,b,rfl⟩
  exact ⟨_,c g b,rfl⟩

end Copies
end QIso.Wiring

