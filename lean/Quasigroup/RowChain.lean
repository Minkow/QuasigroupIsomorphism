import Quasigroup.OneRow

/-! Every finite right module of a faithfully represented algebra has
a short invariant chain with at most one row of information per factor.
The module need not be faithful or semisimple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Rows
open MulOpposite
universe u v w t
variable {R : Type u} [Ring R] {F : Type v} [Field F] {m : ℕ}
    (ρ : R →+* Matrix (Fin m) (Fin m) F)
    {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

variable {G : Type t} [Group G] [DistribMulAction G M]

def Acts (R : Type u) [Ring R] (G : Type t) [Group G]
    (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] [DistribMulAction G M] :=
  ∀ g : G, ∃ r : Rᵐᵒᵖ, ∀ x : M, g • x = r • x

theorem stable (acts : Acts R G (M := M)) (D : Submodule Rᵐᵒᵖ M) :
    InvariantUnder G D.toAddSubgroup := by
  intro g x hx
  obtain ⟨r,h⟩ := acts g
  rw [h]
  exact D.smul_mem r hx

variable [Finite M]

theorem double {D E : Submodule Rᵐᵒᵖ M} (h : D < E) :
    2*Nat.card D ≤ Nat.card E := by
  letI : Finite (Multiplicative M) := Finite.of_equiv M Multiplicative.ofAdd
  have lt : D.toAddSubgroup.toSubgroup < E.toAddSubgroup.toSubgroup := ⟨h.le,fun l => h.not_ge l⟩
  exact Short.doubles lt

variable [Finite F]

theorem build (faithful : Function.Injective ρ) (acts : Acts R G (M := M)) (D : Submodule Rᵐᵒᵖ M) :
    ∃ n, Stages G (Nat.card F ^ m) D.toAddSubgroup ⊤ n ∧
      2^n * Nat.card D ≤ Nat.card M := by
  by_cases h : D = ⊤
  · subst D
    refine ⟨0,.same,?_⟩
    rw [pow_zero,one_mul]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (show D < ⊤ from lt_top_iff_ne_top.mpr h)
  obtain ⟨i,fresh,old⟩ := first_increase ρ D x faithful hx
  let E := addRows ρ D x (i.val+1)
  have lt : D < E := larger ρ D x fresh
  have high : Nat.card E ≤ Nat.card M :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have d := double lt
  have pos : 0 < Nat.card D := Nat.card_pos
  obtain ⟨n,t,u⟩ := build faithful acts E
  refine ⟨n+1,.extend (stable acts E) lt.le (bound ρ D x i old) t,?_⟩
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ d).trans u
termination_by Nat.card M - Nat.card D
decreasing_by
  change Nat.card M - Nat.card E < Nat.card M - Nat.card D
  omega

theorem stages (faithful : Function.Injective ρ) (acts : Acts R G (M := M)) :
    ∃ n, Stages G (Nat.card F ^ m) (⊥ : AddSubgroup M) ⊤ n ∧
      n ≤ Nat.log2 (Nat.card M) := by
  obtain ⟨n,t,h⟩ := build ρ faithful acts ⊥
  have p := Nat.le_mul_of_pos_right (2^n) (Nat.card_pos (α := ↥(⊥ : Submodule Rᵐᵒᵖ M)))
  have a := p.trans_lt (h.trans_lt (Nat.lt_log2_self (n := Nat.card M)))
  exact ⟨n,t,Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp a)⟩

end QIso.Gluing.Rows
