import Supplement.AutomorphismCounts
import Supplement.DeletedModel

/-!
# Implementers of conjugations on a simple summand

An implementer records the action on the summand. We never require a
homomorphic choice of implementers. A second count separates the field
twist from the linear part.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Implementer
open Module
universe v

variable {G V : Type v} [Group G] [AddCommGroup V] (ρ : G →* AddAut V)

def Realizes (f : AddAut V) : Prop :=
  ∃ σ : MulAut G, ∀ g x, f (ρ g x) = ρ (σ g) (f x)

abbrev Additive := {f : AddAut V // Realizes ρ f}

abbrev Linear (D : Type v) [Field D] [Module D V] :=
  {f : V ≃ₗ[D] V // Realizes ρ f.toAddEquiv}

variable {ρ} {f h : AddAut V}

theorem Realizes.difference (a : Realizes ρ f) (b : Realizes ρ h) :
    Realizes ρ (h⁻¹ * f) := by
  obtain ⟨σ,s⟩ := a
  obtain ⟨τ,t⟩ := b
  refine ⟨σ.trans τ.symm,fun g x => ?_⟩
  change h.symm (f (ρ g x)) = ρ (τ.symm (σ g)) (h.symm (f x))
  apply h.injective
  rw [t,τ.apply_symm_apply,h.apply_symm_apply,h.apply_symm_apply,s]

variable {D : Type v} [Field D] [Module D V]

theorem scalar [Nontrivial V] (d : Dense ρ D) (a : AddMonoid.End V)
    (comm : ∀ g x, a (ρ g x) = ρ g (a x)) : ∃ c : D, ∀ x : V, a x = c • x := by
  have c (r : AddMonoid.End V) (m : r ∈ operatorRing ρ) (x : V) : a (r x) = r (a x) := by
    induction m using Subring.closure_induction generalizing x with
    | mem r h => obtain ⟨g,rfl⟩ := h; exact comm _ _
    | zero => exact map_zero a
    | one => rfl
    | add _ _ _ _ u w => exact (map_add a _ _).trans (congrArg₂ (· + ·) (u x) (w x))
    | neg _ _ u => exact (map_neg a _).trans (congrArg Neg.neg (u x))
    | mul _ _ _ _ u w => exact (u _).trans (congrArg _ (w x))
  obtain ⟨y,ny⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := SmallIndex.prescribed (K := D) y ny 1
  refine ⟨l (a y),fun x => ?_⟩
  have t := c _ (d ((LinearMap.toSpanSingleton D V x).comp l)) y
  change a (l y • x) = l (a y) • x at t
  rwa [hl,one_smul] at t

theorem Realizes.twist [Nontrivial V] (d : Dense ρ D)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (a : Realizes ρ f) :
    ∃ σ : D →* D, ∀ c x, f (c • x) = σ c • f x := by
  obtain ⟨τ,t⟩ := a
  have step (c : D) : ∃ b : D, ∀ x : V, f (c • x) = b • f x := by
    let r := f.toAddMonoidHom.comp ((c • AddMonoidHom.id V).comp f.symm.toAddMonoidHom)
    have comm (g : G) (x : V) : r (ρ g x) = ρ g (r x) := by
      obtain ⟨g,rfl⟩ := τ.surjective g
      obtain ⟨y,rfl⟩ := f.surjective x
      change f (c • f.symm (ρ (τ g) (f y))) = ρ (τ g) (f (c • f.symm (f y)))
      rw [←t,f.symm_apply_apply,f.symm_apply_apply,←lin,t]
    obtain ⟨b,hb⟩ := scalar d r comm
    refine ⟨b,fun x => ?_⟩
    have z := hb (f x)
    change f (c • f.symm (f x)) = _ at z
    rwa [f.symm_apply_apply] at z
  choose σ hσ using step
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have inj := smul_left_injective D (show f x ≠ 0 from fun e => n (f.injective (e.trans (map_zero f).symm)))
  refine ⟨⟨⟨σ,?_⟩,?_⟩,hσ⟩
  · apply inj
    dsimp only
    rw [←hσ,one_smul,one_smul]
  intro b c
  apply inj
  dsimp only
  rw [←hσ,mul_smul,hσ,hσ,mul_smul]


variable [Finite V]

def finiteLinear (D V : Type v) [Field D] [AddCommGroup V] [Module D V] [Finite V] :
    Finite (V ≃ₗ[D] V) :=
  Finite.of_injective (fun e : V ≃ₗ[D] V => fun x => e x)
    (fun _ _ h => LinearEquiv.ext (congrFun h))

theorem degree_bound (ρ : G →* AddAut V) (D : Type v) [Field D] [Module D V] :
    Nat.card (Linear ρ D) ≤ Nat.card V ^ finrank D V := by
  letI : FiniteDimensional D V := Module.Finite.of_finite
  let b := finBasis D V
  let label (f : Linear ρ D) (i : Fin (finrank D V)) := f.val (b i)
  have inj : Function.Injective label := by
    intro f h e
    exact Subtype.ext (LinearEquiv.toLinearMap_injective (b.ext (fun i => congrFun e i)))
  have l := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_fun,Nat.card_fin] at l

theorem separate [Finite D] [Nontrivial V] (d : Dense ρ D)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) :
    Nat.card (Additive ρ) ≤ Nat.card V * Nat.card (Linear ρ D) := by
  choose σ t using fun f : Additive ρ => Realizes.twist d lin f.property
  let good (f : AddAut V) := Realizes ρ f ∧ ∀ (c : D) (x : V), f (c • x) = c • f x
  letI : Finite (D →* D) := Index.finite_chars _ _
  letI : Finite (V ≃ₗ[D] V) := finiteLinear D V
  have sep (f h : Additive ρ) (e : σ f = σ h) : good (h.val⁻¹ * f.val) := by
    refine ⟨Realizes.difference f.property h.property,fun c x => ?_⟩
    change h.val.symm (f.val (c • x)) = c • h.val.symm (f.val x)
    apply h.val.injective
    rw [h.val.apply_symm_apply,t,t,h.val.apply_symm_apply,e]
  refine (Index.difference_count Subtype.val Subtype.val_injective σ good sep).trans
    (Nat.mul_le_mul ?_ ?_)
  · obtain ⟨x,nx⟩ := exists_ne (0 : V)
    exact (Index.characters _ _).trans (Nat.card_le_card_of_injective _ (smul_left_injective D nx))
  let j (f : {b // good b}) : Linear ρ D := ⟨{ f.val with map_smul' := f.property.2 },f.property.1⟩
  apply Nat.card_le_card_of_injective j
  intro x y e
  exact Subtype.ext (AddEquiv.ext fun z => DFunLike.congr_fun (congrArg Subtype.val e) z)

end QIso.Supplement.Implementer
