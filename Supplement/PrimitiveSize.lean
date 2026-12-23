import Supplement.SimpleRestriction

/-!
# The simple module to which the base theorem applies

The index allowance costs five powers of the size of the original
space. The strict inequality leaves more than 35 powers of the size
of any embedded copy. No irreducibility of the whole restriction
to the quasisimple subgroup is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}

theorem simple_copy (pos : 0 < Q.a) (N : Subgroup Q.Marginal) :
    ∃ (E : Embedded N) (D : Type v) (_ : Field D) (_ : Module D E.U),
      E.Over D ∧ Dense E.act D := by
  letI : Nontrivial Q.X := finrank_pos_iff.mp pos
  let ρ := action N
  obtain ⟨S,s⟩ := IsAtomic.exists_atom (Submodule (operatorRing ρ) Q.X)
  letI : IsSimpleModule (operatorRing ρ) S := isSimpleModule_iff_isAtom.mpr s
  letI : Nontrivial S := IsSimpleModule.nontrivial (operatorRing ρ) S
  letI : Module (ZMod p) S := (S.toAddSubgroup.toZModSubmodule p).module
  let E : Embedded N := {
    U := S
    act := Restrict.rep ρ S
    inc := S.subtype.toAddMonoidHom
    inj := S.subtype_injective
    eqn := fun _ _ => rfl }
  letI : Field (Restrict.Coeff ρ S) := Restrict.coeffField ρ S
  refine ⟨E,Restrict.Coeff ρ S,inferInstance,?_,?_,?_⟩
  · change Module (End (operatorRing ρ) S) S
    infer_instance
  · exact Restrict.scalar ρ S
  exact Restrict.dense ρ S

def HasBase {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
    (ρ : G →* AddAut V) (k : ℕ) : Prop :=
  ∃ b : Fin k → V, ∀ g : G, (∀ j, ρ g (b j) = b j) → g = 1

theorem base_bound {G : Type u} [Group G] [Finite G] {V : Type v} [AddCommGroup V]
    [Finite V] {ρ : G →* AddAut V} {k : ℕ} (h : HasBase ρ k) :
    Nat.card G ≤ Nat.card V ^ k := by
  obtain ⟨b,t⟩ := h
  let f : G → Fin k → V := fun g i => ρ g (b i)
  have inj : Function.Injective f := by
    intro g l eq
    apply inv_mul_eq_one.mp
    apply t
    intro i
    rw [map_mul,map_inv]
    change (ρ g)⁻¹ (ρ l (b i)) = b i
    rw [←show ρ g (b i) = ρ l (b i) from congrFun eq i]
    exact (ρ g).symm_apply_apply _
  have c := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_fun,Nat.card_fin] at c

variable (A : Q.Anchor) (big : p^(40*Q.a) < Q.imageSize)

include big in
theorem residual_order : p^(35*Q.a) < Nat.card A.R := by
  by_contra! h
  have u := Nat.mul_le_mul A.small h
  rw [index_mul_card,←pow_add,show 5*Q.a+35*Q.a = 40*Q.a by omega] at u
  exact big.not_ge u

include big in
theorem large_copy (E : Embedded A.R) : Nat.card E.U ^ 35 < Nat.card A.R := by
  rw [E.size,←pow_mul,mul_comm]
  exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ E.dimension)).trans_lt
    (residual_order A big)

include big in
theorem no_small_base (E : Embedded A.R) {k : ℕ} (h : k ≤ 6) : ¬ HasBase E.act k := by
  intro b
  exact (large_copy A big E).not_ge ((base_bound b).trans
    (Nat.pow_le_pow_right Nat.card_pos (by omega)))

include big in
theorem high_degree (E : Embedded A.R) (f : Function.Injective E.act)
    {D : Type v} [Field D] [Module D E.U] (lin : E.Over D) :
    35 < finrank D E.U := by
  have h := E.high lin f (residual_order A big)
  rw [mul_comm 35] at h
  exact Nat.lt_of_mul_lt_mul_left h

end QIso.Supplement
