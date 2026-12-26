import Supplement.AutomorphismCounts
import Supplement.ProjectiveTransport
import Quasigroup.NormalWitness
import Quasigroup.PerfectLifts

/-!
# Conjugation on the central quotient

A conjugation of a perfect group is determined by its action modulo
the center. Thus counting all quotient automorphisms costs only the
ambient centralizer, even when the central extension does not split.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
variable {G P : Type v} [Group G] [Group P]

theorem faithful (q : Quasi G) :
    Function.Injective (fun e : MulAut G => centralQuotient e) := by
  intro a b h
  apply MulEquiv.toMonoidHom_injective
  apply Separation.Extension.unique (QuotientGroup.mk' (center G)) _ q.perfect
  · intro x
    exact DFunLike.congr_fun h (QuotientGroup.mk' (center G) x)
  rw [Separation.Extension.central_iff,QuotientGroup.ker_mk']

theorem ambient [Finite P] (R : Subgroup P) [R.Normal] (q : Quasi R) :
    Nat.card P ≤ Nat.card (MulAut (R ⧸ center R)) * Nat.card (centralizer (R : Set P)) := by
  let f : P → MulAut R := MulAut.conjNormal
  apply Index.label_count (centralizer (R : Set P)) id Function.injective_id
    (fun g => centralQuotient (f g))
  intro a b h
  have e : f a = f b := faithful q h
  apply mem_centralizer_iff.mpr
  intro x hx
  have t : a * x * a⁻¹ = b * x * b⁻¹ := congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : R))
  change x * (b⁻¹ * a) = b⁻¹ * a * x
  calc
    _ = b⁻¹ * (b * x * b⁻¹) * a := by group
    _ = _ := by rw [←t]; group

theorem large [Finite P] (R : Subgroup P) [R.Normal] (q : Quasi R) {m u : ℕ}
    (small : Nat.card (centralizer (R : Set P)) ≤ m^2)
    (big : m^40 < Nat.card P) (size : u ≤ m) :
    u^38 < Nat.card (MulAut (R ⧸ center R)) := by
  by_contra! t
  have l := (ambient R q).trans (Nat.mul_le_mul (t.trans (Nat.pow_le_pow_left size 38)) small)
  rw [←pow_add] at l
  exact big.not_ge l

end Threshold
end QIso.Supplement
