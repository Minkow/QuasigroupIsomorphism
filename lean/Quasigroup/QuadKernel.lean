import Quasigroup.QuadFamily
import Quasigroup.QuadWords

/-! Failure of injectivity on the generated subgroup is witnessed by a nonzero additive function supported on at most one plus the binary logarithm of the matrix count. -/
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

def Clean (Γ : Set (Pair n G)) (k : ℕ) :=
  ∀ u : Fin k → Option (Γ × ZMod n),
    (∀ x y, word u (x+y) = word u x + word u y) → word u = 0

omit [Fintype G] in
theorem no_kernel (m : Γ ⊆ valid n M) (safe : Clean Γ k) (a : Fin k → Option Γ)
    {w : Pair n G} (i : w ∈ span a) (j : w.2 = 0) :
    w = 0 := by
  have v : w ∈ valid n M := (AddSubgroup.closure_le _).mpr m (sub a i)
  obtain ⟨u,e⟩ := represent_word a i
  have f : Fits w := v.2
  exact Prod.ext (e.symm.trans (safe u (by rw [e]; exact f.additive j))) j

omit [Fintype G] in
theorem inject (m : Γ ⊆ valid n M) (safe : Clean Γ k) (a : Fin k → Option Γ) :
    Function.Injective (fun v : span a => v.val.2) := by
  intro v w h
  apply Subtype.ext
  exact sub_eq_zero.mp (no_kernel m safe a ((span a).sub_mem v.property w.property)
    (sub_eq_zero.mpr h))

def slots (M : AddSubgroup (Form G)) := (Fintype.card M).log2+1

theorem faithful (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M)) :
    Function.Injective (fun v : AddSubgroup.closure Γ => v.val.2) := by
  obtain ⟨a,h⟩ := small_set Γ (slots M)
  have f := inject m safe a
  rcases h with h|h
  · rw [← h]
    exact f
  have v : span a ≤ valid n M := (sub a).trans ((AddSubgroup.closure_le _).mpr m)
  let D : Family n M := ⟨span a,v,f⟩
  have b := D.card
  change Fintype.card (Dual (span a)) ≤ _ at b
  rw [AddChar.card_eq] at b
  rw [Nat.card_eq_fintype_card] at h
  exact (Nat.lt_log2_self.not_ge (h.trans b)).elim

def generate (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M)) : Family n M :=
  ⟨AddSubgroup.closure Γ,(AddSubgroup.closure_le _).mpr m,faithful m safe⟩

end Predictor

end QIso.Fourier

