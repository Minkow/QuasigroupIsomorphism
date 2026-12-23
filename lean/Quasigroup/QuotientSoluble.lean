import Quasigroup.QuotientPrimitive
import Quasigroup.SolublePrimitive

/-! Solubility is assumed only on the image on the indices. The
generator group may itself have a large nonsoluble kernel. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

open Equiv MulAction Factors Subgroup

def SolubleOn (S : List G) (X : Type v) [MulAction G X] :=
  IsSolvable ((groupOf S).map (toPermHom G X))

omit [DecidableEq X] in
theorem SolubleOn.restrict {T : List G} (h : SolubleOn S X) (le : groupOf T ≤ groupOf S) :
    SolubleOn T X := by
  unfold SolubleOn at *
  exact solvable_of_solvable_injective (Subgroup.inclusion_injective
    (Subgroup.map_mono (f := toPermHom G X) le))

namespace Division
variable (p : Division S D R)
include p

theorem solvable (sol : SolubleOn S X) : IsSolvable p.action.range := by
  let f := (toPermHom G X).comp (groupOf S).subtype
  haveI : IsSolvable f.range := by
    rw [show f = _ from rfl,MonoidHom.range_comp,range_subtype]
    exact sol
  haveI : IsSolvable (↥(groupOf S) ⧸ f.ker) :=
    solvable_of_solvable_injective (f := (QuotientGroup.quotientKerEquivRange f).toMonoidHom)
      (QuotientGroup.quotientKerEquivRange f).injective
  have le : f.ker ≤ p.action.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro g hg
    apply (p.action_kernel g).mpr
    intro x hx
    have e : g.val • x = x := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
    rw [e]
    exact p.refl x hx
  exact solvable_of_surjective (QuotientGroup.lift_surjective_of_surjective _ _
    p.action.rangeRestrict_surjective le)

theorem nonempty_labels : Nonempty (Label D R) := by
  obtain ⟨x,h⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one p.many)
  exact ⟨⟨x,h⟩⟩

variable {a : ℝ} {β : ℕ} (order : PrimitivePrice.{v}) (linear : PrimitiveLinear.{v} a)
    (power : linearConstant a + 1 ≤ β) (sol : SolubleOn S X)
include order linear power sol

theorem image_size : Nat.card p.action.range ≤ (blocks D R).card^β := by
  have size : 0 < (blocks D R).card := lt_trans Nat.zero_lt_one p.many
  rcases subsingleton_or_nontrivial p.action.range with h|h
  · rw [Nat.card_unique]
    exact pow_pos size _
  letI := p.nonempty_labels
  letI := p.primitive_if_moves
  letI := p.solvable sol
  have c := primitive (J := p.action.range) order linear
  have m : Nat.card (Label D R) = (blocks D R).card := by
    rw [Label,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [m] at c
  have b : (1:ℝ) < 2 := by norm_num
  have u : 1 ≤ ((blocks D R).card : ℝ) := by exact_mod_cast size
  have t : (Nat.card p.action.range : ℝ) ≤ ((blocks D R).card : ℝ)^β := by
    apply (Real.logb_le_logb b (by exact_mod_cast (Nat.card_pos (α := p.action.range)))
      (by positivity)).mp
    rw [Real.logb_pow]
    exact c.trans (mul_le_mul_of_nonneg_right power (Real.logb_nonneg b u))
  exact_mod_cast t

end Division
end QIso.Soluble
