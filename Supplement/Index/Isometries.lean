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

theorem using_image (U : Submodule K V) (v : V) {Y : Type u} [Finite Y]
    (f : fixes B U → Y) (e : ∀ a b, f a = f b → a.val v = b.val v) :
    Nat.card (fixes B U) ≤ Nat.card Y * Nat.card (fixes B (U ⊔ K ∙ v)) := by
  letI := Implementer.finiteLinear K V
  apply label_count (fixes B (U ⊔ K ∙ v)) Subtype.val Subtype.val_injective f
  intro a b k
  have d := e a b k
  refine ⟨B.iso.mul_mem (B.iso.inv_mem b.property.1) a.property.1,?_⟩
  intro w m
  obtain ⟨x,l,y,t,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨z,rfl⟩ := mem_span_singleton.mp t
  apply b.val.symm_apply_eq.mpr
  change a.val (x + z • v) = b.val (x + z • v)
  rw [map_add,map_add,map_smul,map_smul,a.property.2 _ l,b.property.2 _ l,d]

theorem next_vector (U : Submodule K V) (v : V) :
    Nat.card (fixes B U) ≤ Nat.card (perp B U) * Nat.card (fixes B (U ⊔ K ∙ v)) := by
  letI := Implementer.finiteLinear K V
  have r (g : fixes B U) : g.val v - v ∈ perp B U := by
    intro x m
    have t := g.property.1 v x
    rw [g.property.2 _ m] at t
    rw [B.sub_left,t,sub_self]
  let f (g : fixes B U) : perp B U := ⟨_,r g⟩
  exact using_image B U v f (fun _ _ k => sub_left_inj.mp (congrArg Subtype.val k))

variable [Finite K]

theorem triangular_until (W : Submodule K V) (a b : ℕ)
    (t : a * Nat.card (fixes B W) ^ 2 ≤ b * Nat.card K ^
      (finrank K (perp B W) * (finrank K (perp B W)+1))) (U : Submodule K V) (incl : U ≤ W) :
    a * Nat.card (fixes B U) ^ 2 ≤ b * Nat.card K ^
      (finrank K (perp B U) * (finrank K (perp B U)+1)) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  rcases incl.eq_or_lt with rfl|r
  · exact t
  obtain ⟨v,hv,p⟩ := Set.exists_of_ssubset (show (U : Set V) ⊂ W from r)
  let D := U ⊔ K ∙ v
  have l : U < D := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun h =>
    p (h (Submodule.mem_sup_right (mem_span_singleton_self _)))⟩
  have strict := Submodule.finrank_lt_finrank_of_lt l
  have u := codimension B U
  have w := codimension B D
  have m : finrank K (perp B D)+1 ≤ finrank K (perp B U) := by omega
  have j := Nat.pow_le_pow_left (next_vector B U v) 2
  rw [mul_pow,Module.natCard_eq_pow_finrank (K := K) (V := perp B U),←pow_mul] at j
  have l : D ≤ W := sup_le r.le ((span_singleton_le_iff_mem v W).mpr hv)
  have recBound := triangular_until W a b t D l
  have j' := Nat.mul_le_mul_left a j
  rw [mul_left_comm a] at j'
  refine (j'.trans (Nat.mul_le_mul_left _ recBound)).trans ?_
  rw [mul_left_comm _ b,←pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right Nat.card_pos
  nlinarith [Nat.mul_le_mul m m]
termination_by finrank K (perp B U)
decreasing_by exact m

theorem triangular (U : Submodule K V) :
    Nat.card (fixes B U) ^ 2 ≤ Nat.card K ^
      (finrank K (perp B U) * (finrank K (perp B U)+1)) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  haveI : Subsingleton (fixes B ⊤) :=
    ⟨fun a b => Subtype.ext (LinearEquiv.ext fun x =>
      (a.property.2 x trivial).trans (b.property.2 x trivial).symm)⟩
  rw [←one_mul (Nat.card (fixes B U)^2)]
  exact (triangular_until B ⊤ 1 1 (by
    rw [Nat.card_unique (α := fixes B ⊤),one_pow,one_mul,one_mul]
    exact Nat.one_le_pow _ _ Nat.card_pos) U le_top).trans_eq (one_mul _)

omit [Finite V] [Finite K] in
theorem fixes_bot : fixes B ⊥ = B.iso := by
  apply le_antisymm (fun _ h => h.1)
  exact fun g h => ⟨h, fun x p => by rw [show x = 0 from p,map_zero]⟩

theorem form_order :
    Nat.card B.iso ^ 2 ≤ Nat.card K ^ (finrank K V * (finrank K V+1)) := by
  have k := codimension B ⊥
  rw [finrank_bot,zero_add] at k
  simpa only [fixes_bot,k] using triangular B ⊥

end QIso.Supplement.Index
