import Quasigroup.ReindexWords
import Quasigroup.QuadCompress

/-! A source key has a corresponding target key. Two independently chosen spanning lists still induce the very same partition after relabeling. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}
variable {E} {Γ : Set (Pair n G)} {Δ : Set (Pair n H)} {k : ℕ}

namespace Matched
variable (w : Matched E Γ Δ)
omit [Fintype G] [Fintype H] [NeZero n]

def keys (b : Fin k → Option Δ) (i : Fin k) := (b i).map w.transport

theorem key (b : Fin k → Option Δ) (x : G) :
    values (w.keys b) x = values b (E x) := by
  funext i
  simp only [keys,values]
  cases b i <;> rfl

include w in
theorem related (a : Fin k → Option Γ) (p : span a = AddSubgroup.closure Γ) {l : ℕ}
    (b : Fin l → Option Δ) (x y : G) (h : values a x = values a y) :
    values b (E x) = values b (E y) := by
  rw [← w.key,← w.key]
  funext i
  apply agree a h
  rw [p]
  exact sub (w.keys b) (AddSubgroup.subset_closure ⟨i,rfl⟩)

include w in
theorem same_keys (a : Fin k → Option Γ) (p : span a = AddSubgroup.closure Γ) {l : ℕ}
    (b : Fin l → Option Δ) (q : span b = AddSubgroup.closure Δ) (x y : G) :
    values a x = values a y ↔ values b (E x) = values b (E y) := by
  refine ⟨w.related a p b x y,fun u => ?_⟩
  have h := w.reverse.related b q a _ _ u
  simpa only [AddEquiv.symm_apply_apply] using h

theorem list_key (a : Fin k → Option Γ) (x : G) :
    values (w.reverse.keys a) (E x) = values a x := by
  rw [key,AddEquiv.symm_apply_apply]

end Matched

end QIso.Fourier.Reindex

