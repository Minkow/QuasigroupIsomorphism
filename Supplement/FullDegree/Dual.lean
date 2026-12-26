import Supplement.Index.Choices
import Supplement.Recognition.Singular

/-!
# Additive characters on a finite polar space

One nontrivial character of the field suffices. Nondegeneracy gives
injectivity, and the annihilator bound for the zero subgroup then
gives surjectivity. No choice of splitting field is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable {Z : Type u} [CommGroup Z]
open Index

theorem separates (O : Model K V) {f : K → Z} (h : AdditiveLabel f)
    (n : ∃ a, f a ≠ 1) {x y : V} (p : ∀ v, f (O.B x v) = f (O.B y v)) : x = y := by
  apply sub_eq_zero.mp
  apply O.B.reg
  intro v
  rw [O.B.sub_left,sub_eq_zero]
  apply Index.separates h n
  intro a
  have s := p (a • v)
  rwa [O.B.scale,O.B.scale,mul_comm a,mul_comm a] at s

def character (ψ : V → Z) (h : ∀ a b, ψ (a+b) = ψ a * ψ b) :
    Characters Z (⊥ : Subgroup (Multiplicative V)) :=
  ⟨{ toFun := fun x => ψ x.toAdd
     map_one' := mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [←h,zero_add,mul_one])
     map_mul' := fun a b => h a.toAdd b.toAdd },bot_le⟩

attribute [local instance] Index.finiteHom

theorem dual [Finite V] [Finite Z] (O : Model K V) (c : PrimeLine Z)
    (ψ : V → Z) (h : ∀ a b, ψ (a+b) = ψ a * ψ b) (n : ∃ x, ψ x ≠ 1) :
    ∃ f : K → Z, AdditiveLabel f ∧ (∃ a, f a ≠ 1) ∧
      ∃ z : V, z ≠ 0 ∧ ∀ v, ψ v = f (O.B z v) := by
  obtain ⟨x,hx⟩ := n
  let f (a : K) := ψ (a • x)
  have hf : AdditiveLabel f := fun a b => by unfold f; rw [add_smul,h]
  have nf : ∃ a, f a ≠ 1 := ⟨1,by unfold f; rwa [one_smul]⟩
  let p (z : V) := character (fun v => f (O.B z v))
    (fun a b => by dsimp only; rw [O.B.add,hf])
  have i : Function.Injective p := fun _ _ e =>
    separates O hf nf (fun v => DFunLike.congr_fun (congrArg Subtype.val e)
      (Multiplicative.ofAdd v))
  have b := character_count c (⊥ : Subgroup (Multiplicative V))
  rw [Subgroup.index_bot,Nat.card_congr Multiplicative.ofAdd.symm] at b
  have sur := ((Nat.bijective_iff_injective_and_card p).mpr
    ⟨i,le_antisymm (Nat.card_le_card_of_injective p i) b⟩).2
  obtain ⟨z,e⟩ := sur (character ψ h)
  have k (v : V) : ψ v = f (O.B z v) :=
    DFunLike.congr_fun (congrArg Subtype.val e.symm) (Multiplicative.ofAdd v)
  refine ⟨f,hf,nf,z,?_,k⟩
  intro a
  apply hx
  rw [k,a,O.B.zero_left]
  exact mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [←hf,zero_add,mul_one])

end QIso.Supplement.FullDegree
