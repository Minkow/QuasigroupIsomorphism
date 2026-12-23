import Quasigroup.QuadCriterion

/-! Whenever the relation test succeeds, a logarithmic number of actual retained functions generates the entire group. Empty slots stand for the zero function. -/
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
variable {Γ : Set (Pair n G)} {k : ℕ}
variable {M : AddSubgroup (Form G)}

theorem size_bound (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M)) :
    Fintype.card (AddSubgroup.closure Γ) ≤ Fintype.card M := by
  let D := generate m safe
  have c := D.card
  change Fintype.card (Dual (AddSubgroup.closure Γ)) ≤ _ at c
  rwa [AddChar.card_eq] at c

theorem short (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M)) :
    ∃ a : Fin (slots M) → Option Γ, span a = AddSubgroup.closure Γ := by
  obtain ⟨a,s⟩ := small_set Γ (slots M)
  refine ⟨a,s.resolve_right (fun e => ?_)⟩
  have u : Fintype.card (span a) ≤ Fintype.card (AddSubgroup.closure Γ) :=
    Fintype.card_le_of_injective (AddSubgroup.inclusion (sub a))
      (AddSubgroup.inclusion_injective _)
  rw [Nat.card_eq_fintype_card] at e
  exact Nat.lt_log2_self.not_ge (e.trans (u.trans (size_bound m safe)))

def values (a : Fin k → Option Γ) (x : G) (i : Fin k) :=
  (entry Γ (a i)).1 x

omit [Fintype G] [NeZero n] in
theorem agree (a : Fin k → Option Γ) {x y : G} (h : values a x = values a y)
    {u : Pair n G} (i : u ∈ span a) : u.1 x = u.1 y := by
  induction i using AddSubgroup.closure_induction with
  | mem v e =>
    obtain ⟨j,rfl⟩ := e
    exact congrFun h j
  | zero => rfl
  | add v w _ _ l r => exact congrArg₂ (· + ·) l r
  | neg v _ t => exact congrArg Neg.neg t

variable (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M))

omit [Fintype G] in
theorem at_point (D : Family n M) (x : G) (w : D.members) :
    D.readout x w = primitive n (w.val.1 x) := rfl

theorem partition (a : Fin k → Option Γ) (v : span a = AddSubgroup.closure Γ) (x y : G) :
    values a x = values a y ↔ (generate m safe).readout x = (generate m safe).readout y := by
  constructor
  · intro h
    apply AddChar.ext
    intro w
    rw [at_point,at_point]
    have e : w.val ∈ span a := v.symm ▸ (show w.val ∈ AddSubgroup.closure Γ from w.property)
    exact congrArg (primitive n) (agree a h e)
  intro h
  funext i
  have e : entry Γ (a i) ∈ AddSubgroup.closure Γ :=
    sub a (AddSubgroup.subset_closure ⟨i,rfl⟩)
  let w : (generate m safe).members := ⟨_,e⟩
  have p := congrArg (fun χ : (generate m safe).Value => χ w) h
  dsimp only at p
  rw [at_point,at_point] at p
  exact primitive_inj p

end Predictor

end QIso.Fourier

