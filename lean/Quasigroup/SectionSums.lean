import Quasigroup.SectionExtension

/-! A finite family is split one summand at a time, after passing
to the required subquotient. No summand projection on that
subquotient is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

namespace AllSections
universe t

omit [Fact p.Prime]

theorem of_section (h : AllSections.{u,v,d} p G V) (R : Section G V W) :
    AllSections.{u,w,d} p G W := fun S => h (R.trans S)

theorem of_equiv (h : AllSections.{u,v,d} p G V) (e : W ≃+ V)
    (eqv : ∀ (g : G) w, e (g • w) = g • e w) : AllSections.{u,w,d} p G W := by
  intro M _ _ _ _ R
  refine h ((Section.graphOf e.symm.toAddMonoidHom e.symm.surjective ?_).trans R)
  intro g v
  change e.symm _ = g • e.symm v
  apply e.injective
  rw [eqv,e.apply_symm_apply,e.apply_symm_apply]

theorem of_zero [Subsingleton V] : AllSections p G V := by
  intro M _ _ _ _ R P
  refine ⟨0,fun g => ?_⟩
  rw [smul_zero,sub_zero]
  obtain ⟨v,h⟩ := R.onto (P.error g)
  rw [Subsingleton.elim v 0] at h
  exact R.unique h R.zero

variable (G) {I : Type t}

def optionPair (A : Option I → Type v) [∀ i, AddCommGroup (A i)] [∀ i, DistribMulAction G (A i)] :
    Pair G (A none) (∀ i, A i) (∀ i, A (some i)) where
  left := AddMonoidHom.single A none
  right := AddMonoidHom.mk' (fun x i => x (some i)) (fun _ _ => rfl)
  left_eq := by
    intro g z
    funext i
    cases i <;> simp
  right_eq := fun _ _ => rfl
  onto y := ⟨fun i => match i with | none => 0 | some j => y j,rfl⟩
  exact := by
    intro x
    change (fun i => x (some i)) = (0 : ∀ i, A (some i)) ↔ ∃ z, Pi.single none z = x
    constructor
    · intro h
      refine ⟨x none,funext ?_⟩
      rintro (_|i)
      · exact Pi.single_eq_same _ _
      rw [Pi.single_eq_of_ne (by simp)]
      exact (congrFun h i).symm
    rintro ⟨z,rfl⟩
    exact funext (fun _ => Pi.single_eq_of_ne (by simp) _)

def relabel {J : Type*} (e : I ≃ J) (A : J → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, DistribMulAction G (A i)] :
    Section G (∀ i, A (e i)) (∀ j, A j) where
  rel x y := ∀ i, x i = y (e i)
  zero _ := rfl
  sub h k i := congrArg₂ (· - ·) (h i) (k i)
  equiv g _ _ h i := congrArg (g • ·) (h i)
  unique h k := funext fun j => by
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (h i).symm.trans (k i)
  onto y := ⟨fun i => y (e i),fun _ => rfl⟩

variable {G}

theorem family [Finite I] {A : I → Type v} [∀ i, AddCommGroup (A i)] [∀ i, DistribMulAction G (A i)]
    (h : ∀ i, AllSections.{u,v,d} p G (A i)) : AllSections.{u,max v t,d} p G (∀ i, A i) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro M _ _ _ _ R
    exact ih (A := fun i => A (e i)) (fun i => h (e i)) ((relabel G e A).trans R)
  | h_empty =>
    intro M _ _ _ _ R
    exact of_zero (p := p) R
  | h_option ih =>
    exact extension (p := p) (optionPair G A) (h none) (ih (A := fun i => A (some i)) (fun i => h (some i)))

end AllSections
end QIso.BlockTest
