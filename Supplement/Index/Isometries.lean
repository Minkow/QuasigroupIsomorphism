import Supplement.Perpendicular
import Supplement.AutomorphismCounts
import Supplement.Normalizer.Implementers

/-!
# Order of an isometry group

After fixing U pointwise, the image of one more vector differs
from it by a vector in the perpendicular of U. We use the resulting
triangular exponent without requiring a flag of nonsingular spaces.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Isometry Sesqui
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
open Submodule

def fixes (B : Form K V) (U : Submodule K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g ∈ B.iso ∧ ∀ x ∈ U, g x = x}
  one_mem' := ⟨B.iso.one_mem,fun _ _ => rfl⟩
  mul_mem' {a b} r s := ⟨B.iso.mul_mem r.1 s.1,fun x h => by
    rw [LinearEquiv.mul_apply,s.2 _ h,r.2 _ h]⟩
  inv_mem' {a} r := ⟨B.iso.inv_mem r.1,fun x h => a.symm_apply_eq.mpr (r.2 _ h).symm⟩

variable [Finite V] (B : Form K V)

theorem next_vector (U : Submodule K V) (v : V) :
    Nat.card (fixes B U) ≤ Nat.card (perp B U) * Nat.card (fixes B (U ⊔ K ∙ v)) := by
  letI := Implementer.finiteLinear K V
  have r (g : fixes B U) : g.val v - v ∈ perp B U := by
    intro x m
    have t := g.property.1 v x
    rw [g.property.2 _ m] at t
    rw [B.sub_left,t,sub_self]
  let f (g : fixes B U) : perp B U := ⟨_,r g⟩
  apply label_count (fixes B (U ⊔ K ∙ v)) Subtype.val Subtype.val_injective f
  intro a b k
  have d : a.val v = b.val v := sub_left_inj.mp (congrArg Subtype.val k)
  refine ⟨B.iso.mul_mem (B.iso.inv_mem b.property.1) a.property.1,?_⟩
  intro w m
  obtain ⟨x,l,y,t,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨z,rfl⟩ := mem_span_singleton.mp t
  apply b.val.symm_apply_eq.mpr
  change a.val (x + z • v) = b.val (x + z • v)
  rw [map_add,map_add,map_smul,map_smul,a.property.2 _ l,b.property.2 _ l,d]

variable [Finite K]

theorem triangular (U : Submodule K V) :
    Nat.card (fixes B U) ^ 2 ≤ Nat.card K ^
      (finrank K (perp B U) * (finrank K (perp B U)+1)) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  by_cases e : U = ⊤
  · subst U
    haveI : Subsingleton (fixes B ⊤) :=
      ⟨fun a b => Subtype.ext (LinearEquiv.ext fun x =>
        (a.property.2 x trivial).trans (b.property.2 x trivial).symm)⟩
    rw [Nat.card_unique,one_pow]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨v,p⟩ := not_forall.mp (mt (Submodule.eq_top_iff'.mpr) e)
  let W := U ⊔ K ∙ v
  have l : U < W := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun h =>
    p (h (Submodule.mem_sup_right (mem_span_singleton_self _)))⟩
  have t := Submodule.finrank_lt_finrank_of_lt l
  have u := codimension B U
  have w := codimension B W
  have m : finrank K (perp B W)+1 ≤ finrank K (perp B U) := by omega
  have j := Nat.pow_le_pow_left (next_vector B U v) 2
  rw [mul_pow,Module.natCard_eq_pow_finrank (K := K) (V := perp B U),←pow_mul] at j
  refine (j.trans (Nat.mul_le_mul_left _ (triangular W))).trans ?_
  rw [←pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  nlinarith [Nat.mul_le_mul m m]
termination_by finrank K (perp B U)
decreasing_by exact m

theorem form_order :
    Nat.card B.iso ^ 2 ≤ Nat.card K ^ (finrank K V * (finrank K V+1)) := by
  have l : fixes B ⊥ = B.iso := by
    apply le_antisymm (fun _ h => h.1)
    exact fun g h => ⟨h, fun x p => by rw [show x = 0 from p,map_zero]⟩
  have k := codimension B ⊥
  rw [finrank_bot,zero_add] at k
  simpa only [l,k] using triangular B ⊥

end QIso.Supplement.Index
