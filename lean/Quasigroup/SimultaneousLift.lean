import Quasigroup.FlagProjection

/-! A single upper unitriangular change of coordinates for all
labels at once. The only hypothesis on first cohomology concerns
subquotients of off-diagonal rectangles. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

attribute [local instance] contra diagonal
variable {n : ℕ} {A : Fin n → Type t} [∀ j, AddCommGroup (A j)]
    [∀ j, DistribMulAction G (A j)] [∀ j, Module (ZMod p) (A j)] [∀ j, Finite (A j)]

def Rectangles (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (A : Fin n → Type t)
    [∀ j, AddCommGroup (A j)] [∀ j, DistribMulAction G (A j)] [∀ j, Module (ZMod p) (A j)] :=
  ∀ i j, i < j → AllSections.{u,t,t} p G (Covector p (A j) ⊗[ZMod p] A i)

theorem System.lift (S : System G (∀ j, A j)) (h : S.covers) (good : Rectangles p G A) :
    ∃ T : (∀ j, A j) ≃+ (∀ j, A j), Upper (1 : G) T ∧ S.realizes T := by
  induction n with
  | zero =>
    refine ⟨AddEquiv.refl _,fun i => Fin.elim0 i,fun g => ?_⟩
    obtain ⟨f,hf,_⟩ := h g
    exact ⟨f,hf,fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    have ok : Rectangles p G B := by
      intro i j hij M _ _ _ _ R
      exact good _ _ (Fin.succ_lt_succ_iff.mpr hij) R
    obtain ⟨T,upper,ready⟩ := ih (A := B) (S.tail (pack A)) (S.tail_covers h) ok
    let C := fun j => Covector p (B j) ⊗[ZMod p] A 0
    letI f (j : Fin n) : Finite (C j) := by
      letI : Finite (B j →+ A 0) := finite_homs _ _
      exact Finite.of_equiv _ (contract p (B j) (A 0)).symm.toEquiv
    have rows : AllSections.{u,t,t} p G (∀ j, C j) := by
      intro M _ _ _ _ R
      exact AllSections.family (p := p) (A := C) (fun j => good _ _ (Fin.succ_pos j)) R
    obtain ⟨L,hL⟩ := S.prepend_row (p := p) (pack A) T (fullRow p G B (A 0))
      pack_act ready rows
    exact ⟨_,Upper.prepend (A := A) upper L,hL⟩

def unitOf (T : V ≃+ V) : (AddMonoid.End V)ˣ :=
  ⟨T.toAddMonoidHom,T.symm.toAddMonoidHom,DFunLike.ext _ _ T.apply_symm_apply,
    DFunLike.ext _ _ T.symm_apply_apply⟩

theorem lift_group (H : Subgroup (AddMonoid.End (∀ i, A i))ˣ)
    (h : ∀ g : G, ∃ x ∈ H, Upper g x.val) (good : Rectangles p G A) :
    ∃ z : (AddMonoid.End (∀ i, A i))ˣ, Upper (1 : G) z.val ∧
      ∀ g : G, z * rep (∀ i, A i) g * z⁻¹ ∈ H := by
  let S := System.ofGroup G H
  have c : S.covers := by
    intro g
    obtain ⟨x,hx,a⟩ := h g
    exact ⟨_,⟨x,hx,rfl⟩,a⟩
  obtain ⟨T,u,e⟩ := S.lift c good
  refine ⟨unitOf T,u,fun g => ?_⟩
  obtain ⟨f,⟨x,hx,rfl⟩,t⟩ := e g
  have eq : unitOf T * rep (∀ i, A i) g * (unitOf T)⁻¹ = x := by
    apply Units.ext
    apply DFunLike.ext
    intro a
    change T (g • T.symm a) = x.val a
    rw [←t,T.apply_symm_apply]
  rw [eq]
  exact hx

end QIso.FlagLift
