import Quasigroup.JointSingleBase
import Quasigroup.JointNatural

/-! The terminal derived group is computed without structural input. It is the largest perfect subgroup, and contains every quasisimple anchor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable (s : Q.Input)

abbrev stableGroup := groupOf (Q.stableList s)

theorem stable_normal : (Q.stableGroup s).Normal := by
  rw [stableGroup,Q.stableList_eq]
  infer_instance

theorem stable_perfect : Perfect (Q.stableGroup s) := by
  rw [stableGroup,Q.stableList_eq]
  exact Separation.stable ⊤ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
    Q.slotSize)

theorem stable_greatest {H : Subgroup Q.Marginal} (h : Perfect H) : H ≤ Q.stableGroup s := by
  rw [stableGroup,Q.stableList_eq]
  exact h.contained le_top _

def stableGen : Twins.Generators (Q.stableGroup s) :=
  ⟨internal _,internal_all _⟩

theorem stableGen_size : (Q.stableGen s).list.length ≤ Q.rounds := by
  simpa only [stableGen,internal,List.length_map,List.length_attach] using Q.stableList_size s

namespace Anchor
variable {Q} (A : Q.Anchor)

theorem perfect : Perfect A.R := by
  have p : Perfect (⊤ : Subgroup A.R) := A.quasi.perfect
  have e := p.image A.R.subtype
  rwa [← MonoidHom.range_eq_map,range_subtype] at e

theorem contained : A.R ≤ Q.stableGroup s := Q.stable_greatest s A.perfect

def Controls := ∀ H : Subgroup Q.Marginal, Perfect H → H ≤ A.R

theorem controls_of_soluble (sol : letI := A.normal; IsSolvable (Q.Marginal ⧸ A.R)) :
    A.Controls := by
  letI := A.normal
  exact fun _ => under sol

theorem exact (h : A.Controls) : Q.stableGroup s = A.R :=
  le_antisymm (h _ (Q.stable_perfect s)) (A.contained s)

end Anchor

end QIso.Tensor.Problem
