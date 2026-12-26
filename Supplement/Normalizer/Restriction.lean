import Supplement.Normalizer.Implementers
import Supplement.SimpleRestriction
import Quasigroup.CliffordCenter

/-!
# Realizing ambient conjugations on one summand

Primitivity identifies every translated simple summand with the original
one over the operator ring. Faithfulness then identifies the ambiguity of
the ambient element with the centralizer of the normal subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Implementer
open Module Subgroup Clifford
universe v
variable {V : Type v} [AddCommGroup V] [Finite V] [Nontrivial V]

section
variable {G R : Type v} [Group G] [Ring R] [Module R V]

theorem slide_copy (M : Motion G R V) (i : M.Irreducible) (p : M.Primitive)
    (S : Submodule R V) (s : IsSimpleModule R S) (a : G) :
    ∃ f : AddAut S, ∀ (r t : R), (∀ y : V, M.act a (r • y) = t • M.act a y) →
      ∀ x : S, f (r • x) = t • f x := by
  letI := M.simple a S s
  obtain ⟨e⟩ := M.homogeneous i p S s (M.move a S)
  refine ⟨(M.slide a S).trans e.toAddEquiv,fun r t h x => ?_⟩
  have eq : M.slide a S (r • x) = t • M.slide a S x := Subtype.ext (h x.val)
  exact (congrArg e eq).trans (map_smul e t _)

end

section
variable {G : Type v} [Group G] (π : G →* AddAut V) (R : Subgroup G) [R.Normal]

theorem translated (i : (motion π R).Irreducible) (p : (motion π R).Primitive)
    (S : Submodule (operatorRing (π.comp R.subtype)) V)
    (s : IsSimpleModule (operatorRing (π.comp R.subtype)) S) (a : G) :
    ∃ f : AddAut S, ∀ g x, f (Restrict.rep (π.comp R.subtype) S g x) =
      Restrict.rep (π.comp R.subtype) S (MulAut.conjNormal a g) (f x) := by
  let M : Motion G (operatorRing (π.comp R.subtype)) V := motion π R
  obtain ⟨f,t⟩ := slide_copy M i p S s a
  refine ⟨f,fun g => t (coefficient π R g) (coefficient π R (MulAut.conjNormal a g)) ?_⟩
  intro y
  change (π a * π g.val) y = (π (MulAut.conjNormal a g).val * π a) y
  rw [←map_mul,←map_mul,MulAut.conjNormal_apply,inv_mul_cancel_right]

theorem ambient_bound [Finite G] {U : Type v} [AddCommGroup U] [Finite U]
    (ρ : R →* AddAut U) (faith : Function.Injective ρ)
    (lift : ∀ a : G, ∃ f : AddAut U, ∀ g x, f (ρ g x) = ρ (MulAut.conjNormal a g) (f x)) :
    Nat.card G ≤ Nat.card (Additive ρ) * Nat.card (centralizer (R : Set G)) := by
  choose f t using lift
  let j (a : G) : Additive ρ := ⟨f a,MulAut.conjNormal a,t a⟩
  apply Index.label_count (centralizer (R : Set G)) id Function.injective_id j
  intro a b h
  apply mem_centralizer_iff.mpr
  intro g m
  let u : R := ⟨g,m⟩
  have eq : MulAut.conjNormal a u = MulAut.conjNormal b u := by
    apply faith
    apply AddEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (f a).surjective y
    rw [←t,show f a = f b from congrArg Subtype.val h,t]
  have e : a * g * a⁻¹ = b * g * b⁻¹ := congrArg Subtype.val eq
  change g * (b⁻¹ * a) = b⁻¹ * a * g
  calc
    _ = b⁻¹ * (b * g * b⁻¹) * a := by group
    _ = _ := by rw [←e]; group

end

theorem field_data (p : ℕ) [Fact p.Prime] (D U : Type v) [Field D] [AddCommGroup U]
    [Finite U] [Nontrivial U] [Module (ZMod p) U] [Module D U] : Finite D ∧ CharP D p := by
  obtain ⟨x,nx⟩ := exists_ne (0 : U)
  refine ⟨Finite.of_injective _ (smul_left_injective D nx),?_⟩
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  apply smul_left_injective D nx
  change (p : D) • x = (0 : D) • x
  rw [Nat.cast_smul_eq_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,
    zero_smul,zero_smul]

omit [Nontrivial V] in
theorem coefficients {G : Type v} [Group G] (ρ : G →* AddAut V)
    (S : Submodule (operatorRing ρ) V) [IsSimpleModule (operatorRing ρ) S] :
    ∃ (D : Type v) (_ : Field D) (_ : Module D S),
      (∀ g (c : D) x, Restrict.rep ρ S g (c • x) = c • Restrict.rep ρ S g x) ∧
      Dense (Restrict.rep ρ S) D := by
  letI : Field (Restrict.Coeff ρ S) := Restrict.coeffField ρ S
  refine ⟨Restrict.Coeff ρ S,inferInstance,?_,?_,?_⟩
  · change Module (End (operatorRing ρ) S) S
    infer_instance
  · exact Restrict.scalar ρ S
  exact Restrict.dense ρ S

variable {P : Type v} [Group P] (π : P →* AddAut V) (N : Subgroup P) [N.Normal]
  (irr : (motion π N).Irreducible) (prim : (motion π N).Primitive) (mono : Function.Injective π)

include irr prim mono in
theorem faithful (S : Submodule (operatorRing (π.comp N.subtype)) V)
    (s : IsSimpleModule (operatorRing (π.comp N.subtype)) S) :
    Function.Injective (Restrict.rep (π.comp N.subtype) S) := by
  intro g l e
  exact one_copy (N := N) irr prim mono (S := S) s
    (fun y => congrArg Subtype.val (DFunLike.congr_fun e y))

include irr prim mono in
theorem summand [Finite P] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    ∃ (D U : Type v) (_ : Field D) (_ : Finite D) (_ : CharP D p)
      (_ : AddCommGroup U) (_ : Finite U) (_ : Nontrivial U)
      (_ : Module D U) (ρ : N →* AddAut U) (ι : U →+ V),
      Function.Injective ι ∧ (∀ g x, ι (ρ g x) = π g.val (ι x)) ∧
      (Nat.card U = Nat.card V ∨ Nat.card U ^ 2 ≤ Nat.card V) ∧ Function.Injective ρ ∧ (∀ g (c : D) x, ρ g (c • x) = c • ρ g x) ∧
      Dense ρ D ∧ Nat.card U ≤ Nat.card V ∧
      Nat.card P ≤ Nat.card (Additive ρ) * Nat.card (centralizer (N : Set P)) := by
  obtain ⟨S,h⟩ := IsAtomic.exists_atom (Submodule (operatorRing (π.comp N.subtype)) V)
  letI : IsSimpleModule (operatorRing (π.comp N.subtype)) S := isSimpleModule_iff_isAtom.mpr h
  letI : Nontrivial S := IsSimpleModule.nontrivial (operatorRing (π.comp N.subtype)) S
  obtain ⟨D,_,_,lin,d⟩ := coefficients (π.comp N.subtype) S
  letI : Module (ZMod p) S := (S.toAddSubgroup.toZModSubmodule p).module
  obtain ⟨fin,ch⟩ := field_data p D S
  have faith := faithful π N irr prim mono S inferInstance
  have copies : Nat.card S = Nat.card V ∨ Nat.card S ^ 2 ≤ Nat.card V := by
    obtain ⟨n,⟨e⟩⟩ := (motion π N).copies irr prim S
      (inferInstance : IsSimpleModule (operatorRing (π.comp N.subtype)) S)
    have t := Nat.card_congr e.toEquiv
    rw [Nat.card_fun,Nat.card_fin] at t
    rcases le_or_gt 2 n with l|l
    · exact Or.inr ((Nat.pow_le_pow_right Nat.card_pos l).trans_eq t.symm)
    left
    have a : 1 < Nat.card V := Finite.one_lt_card
    have m : n ≠ 0 := fun z => a.ne' (by rw [t,z,pow_zero])
    rw [t,show n = 1 by omega,pow_one]
  exact ⟨D,S,inferInstance,fin,ch,
    inferInstance,inferInstance,inferInstance,inferInstance,Restrict.rep (π.comp N.subtype) S,
    S.subtype.toAddMonoidHom,S.subtype_injective,fun _ _ => rfl,copies,
    faith,lin,d,Nat.card_le_card_of_injective _ S.subtype_injective,
    ambient_bound N _ faith (translated π N irr prim S inferInstance)⟩

include irr prim mono in
theorem restriction [Finite P] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    ∃ (D U : Type v) (_ : Field D) (_ : Finite D) (_ : CharP D p)
      (_ : AddCommGroup U) (_ : Finite U) (_ : Nontrivial U)
      (_ : Module D U) (ρ : N →* AddAut U),
      Function.Injective ρ ∧ (∀ g (c : D) x, ρ g (c • x) = c • ρ g x) ∧
      Dense ρ D ∧ Nat.card U ≤ Nat.card V ∧
      Nat.card P ≤ Nat.card (Additive ρ) * Nat.card (centralizer (N : Set P)) := by
  obtain ⟨D,U,_,_,_,_,_,_,_,ρ,_,_,_,_,faith,lin,d,size,b⟩ :=
    summand π N irr prim mono p
  exact ⟨D,U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ρ,faith,lin,d,size,b⟩

end QIso.Supplement.Implementer
