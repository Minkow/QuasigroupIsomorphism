import Quasigroup.QuadEncode

/-! Use the character of evaluation on the generated group as the common observation. Finite duality supplies the entire predictor family and its size bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor

structure Family (n : ℕ) [NeZero n] (M : AddSubgroup (Form G)) where
  members : AddSubgroup (Pair n G)
  good : members ≤ valid n M
  faithful : Function.Injective (fun a : members => a.val.2)

namespace Family
variable {M : AddSubgroup (Form G)} (D : Family n M)

abbrev Value := Dual D.members

def readout (x : G) : D.Value where
  toFun a := primitive n (a.val.1 x)
  map_zero_eq_one' := AddChar.map_zero_eq_one _
  map_add_eq_mul' _ _ := AddChar.map_add_eq_mul _ _ _

def phase (a : D.members) := (show Fits a.val from (D.good a.property).2).phase

def tuple (i : Dual D.Value) : Phase G :=
  D.phase (AddChar.doubleDualEquiv.symm i)

theorem tuple_at (a : D.members) : D.tuple (AddChar.doubleDualEmb a) = D.phase a := by
  exact congrArg D.phase (AddChar.doubleDualEquiv.symm_apply_apply a)

theorem evaluate (i : Dual D.Value) (x : G) :
    (D.tuple i).q x = i (D.readout x) := by
  change AddChar.doubleDualEmb (AddChar.doubleDualEquiv.symm i) (D.readout x) = _
  rw [AddChar.doubleDualEmb_doubleDualEquiv_symm_apply]

theorem polar (i : Dual D.Value) : (D.tuple i).B ∈ M :=
  (D.good (AddChar.doubleDualEquiv.symm i).property).1

theorem separate : Function.Injective (fun i => (D.tuple i).B) := by
  intro i j h
  exact AddChar.doubleDualEquiv.symm.injective (D.faithful h)

theorem card : Fintype.card D.Value ≤ Fintype.card M := by
  apply (AddChar.card_eq (α := D.members)).le.trans
  exact Fintype.card_le_of_injective
    (fun a : D.members => (⟨a.val.2,(D.good a.property).1⟩ : M))
    (fun _ _ h => D.faithful (congrArg Subtype.val h))

theorem contains (w : Pair n G) (u : w ∈ D.members) :
    ∃ i, (D.tuple i).q = fun x => primitive n (w.1 x) := by
  refine ⟨AddChar.doubleDualEmb (⟨w,u⟩ : D.members),?_⟩
  rw [tuple_at]
  rfl

end Family

end Predictor

end QIso.Fourier

