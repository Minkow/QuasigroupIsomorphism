import Quasigroup.ScoreBatch

/-! At every direction form a single integer-test relation for all digit functions. A cover of this relation supplies precisely the off-graph estimates. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)

def derivative (g : G → ℤ) (h x : G) := g (x+h)*g x

omit [Fintype G] [Module (ZMod n) G] in
theorem derivative_eq (h : G) :
    complex (derivative g h) = diff (complex g) h := by
  funext x
  simp [derivative,complex,diff]

def directions (n : ℕ) [NeZero n] [Module (ZMod n) G]
    (F : C → G → ℤ) (b : ℕ) (h : G) :=
  batch (fun _ : G => (0 : ZMod n)) (fun c => derivative (F c) h) b

theorem direction_limit (p : 0 < b) (u : ∀ c, Small (complex (F c))) (h : G) :
    (directions n F b h).card ≤ Fintype.card C*(n*b^2) :=
  batch_limit _ _ p (fun c => by rw [derivative_eq]; exact (u c).diff_bound _)

theorem ordinary (h : G) (ξ : Dual G) :
    correlation (complex (derivative g h)) (table (fun _ => (0 : ZMod n)) ξ) =
      hat (diff (complex g) h) ξ := by
  simp only [correlation,derivative_eq,table,zero_add,eval_row,hat]

def Covered (M : AddSubgroup (Form G)) (bad : G → Prop) (R : G → Finset (Dual G)) :=
  ∀ h, ¬bad h → ∀ ξ ∈ R h, ∃ B ∈ M, B h = ξ

theorem captured (p : 0 < b) {M : AddSubgroup (Form G)} {bad : G → Prop}
    (v : Covered M bad (directions n F b)) (c : C) :
    Captured M bad (complex (F c)) (1/(b:ℝ)) := by
  intro h t ξ outside
  by_contra! a
  have e : ξ ∈ directions n F b h := by
    apply sufficient _ _ p c
    rw [ordinary]
    exact a.le
  obtain ⟨B,i,j⟩ := v h t ξ e
  exact outside B i j

end QIso.Fourier.Score

