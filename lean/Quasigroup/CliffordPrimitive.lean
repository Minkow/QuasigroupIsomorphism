import Quasigroup.CliffordSplitting

/-! A primitive irreducible action restricts homogeneously to any normalized ring. The simple module is arbitrary and no choice of a decomposition enters the statement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

namespace Motion
variable (A : Motion G R V) {S T : Submodule R V}

def Primitive : Prop :=
  ∀ (I : Type v) [Fintype I] (U : AddSubgroup V) [Nontrivial U] (b : V ≃+ (I → U)),
    (∀ g, ∃ σ : Equiv.Perm I, ∀ x i, (∀ j, j ≠ i → b x j = 0) →
      ∀ j, j ≠ σ i → b (A.act g x) j = 0) → Subsingleton I

variable [Finite V] (h : A.Irreducible) (p : A.Primitive)
include h p

theorem component_top (S : Submodule R V) (c : S ∈ isotypicComponents R V) : S = ⊤ := by
  letI : Fintype (A.Positions S) := Fintype.ofFinite _
  let U := S.toAddSubgroup
  haveI : Nontrivial S := S.nontrivial_iff_ne_bot.mpr (bot_lt_isotypicComponents c).ne'
  haveI : Nontrivial U := (inferInstance : Nontrivial S)
  have e : Subsingleton (A.Positions S) := by
    apply p _ U (A.uniform S h c)
    intro g
    refine ⟨A.permute S g,?_⟩
    intro x i m
    exact (A.support S h c _ _).mpr (A.carried S g i x ((A.support S h c _ _).mp m))
  apply top_unique
  rw [←A.span h (bot_lt_isotypicComponents c).ne']
  apply sSup_le
  intro T t
  exact (congrArg (fun i : A.Positions S => i.val)
    (Subsingleton.elim (⟨T,t⟩ : A.Positions S) ⟨S,A.start S⟩)).le

variable [Nontrivial V]

theorem homogeneous (S : Submodule R V) (s : IsSimpleModule R S) :
    IsIsotypicOfType R V S := by
  haveI := A.semisimple h
  exact isotypicComponent_eq_top_iff.mp
    (A.component_top h p _ ⟨S,s,rfl⟩)

theorem copies (S : Submodule R V) (s : IsSimpleModule R S) :
    ∃ n, Nonempty (V ≃ₗ[R] (Fin n → S)) := by
  haveI := A.semisimple h
  exact (A.homogeneous h p S s).linearEquiv_fun

end Motion

end QIso.Clifford

