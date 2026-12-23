import Quasigroup.LinearInduction
import Quasigroup.LatinWeight

/-!
# Composition-factor theorem for table groups (§8)

The three inputs are sufficient bounds. The primitive trichotomy and
primitive linear classification imply the first two, respectively.
The constant is independent of the table and of every algorithm parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv
universe u
variable {a : ℝ} {G α : Type u} [Group G] [Finite G] [Fintype α] [Nonempty α]

def tableConstant (a : ℝ) := (1+4)*(8*linearConstant a+16)

theorem linear_pos (a : ℝ) : 0 ≤ linearConstant a := by
  unfold linearConstant
  linarith [le_max_right a 6]

theorem table_mass (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) (P : Table α) (ρ : G →* Perm α)
    (faithful : Function.Injective ρ) (acts : ∀ g, P.Iso P (ρ g)) :
    omegaSum G ≤ tableConstant a*Real.logb 2 (Fintype.card α) :=
  weight_of_index maroti.permutation (by norm_num) P ρ faithful acts
    (jp.index_bound maroti).index (linear_pos a) schreier

theorem automorphism_mass (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) (P : Table α) (J : Subgroup (Perm α)) (le : J ≤ P.aut) :
    omegaSum J ≤ tableConstant a*Real.logb 2 (Fintype.card α) :=
  table_mass maroti jp schreier P J.subtype J.subtype_injective (fun x => le x.property)

theorem autotopism_mass (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) (P : Table α) (r b s : G →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ 2*tableConstant a*Real.logb 2 (Fintype.card α) := by
  have h := table_mass maroti jp schreier P.cells (cellAction r b)
    (cell_faithful P r b s faithful acts) (fun x => P.cells_iso P (acts x))
  rw [Fintype.card_prod,← sq,Nat.cast_pow,Real.logb_pow] at h
  exact h.trans (le_of_eq (by push_cast; ring))

theorem paratopism_mass (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) (P : Table α) (τ : G →* Perm (Fin 3))
    (r b s : τ.ker →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    omegaSum G ≤ 2*tableConstant a*Real.logb 2 (Fintype.card α) := by
  rw [roles_free τ]
  exact autotopism_mass maroti jp schreier P r b s faithful acts

theorem elementary_mass (maroti : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (schreier : Schreier.{u}) :
    ElementaryBound.{u} (tableConstant a) :=
  elementary_of_index maroti.permutation (by norm_num) (jp.index_bound maroti).index
    (linear_pos a) schreier

end QIso.Factors
