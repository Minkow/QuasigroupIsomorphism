import Quasigroup.EnergyEvent

/-! Resample one row and one column. For each fixed cell the new variables preserve uniform measure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B]
  {I : Type w} [Fintype I] [DecidableEq I]

abbrev Board (I A : Type*) := (I → A) × (I → A)
open Function

def refill (W : Board I A) (i : I × I) (x y : A) : Board I A :=
  (update W.1 i.1 x,update W.2 i.2 y)

def switch (i : I × I) (U : Board I A × A × A) : Board I A × A × A :=
  (refill U.1 i U.2.1 U.2.2,U.1.1 i.1,U.1.2 i.2)

omit [Fintype A] [Fintype I] [AddCommGroup A] in
theorem twice (i : I × I) : Involutive (switch (A := A) i) := by
  rintro ⟨⟨a,b⟩,x,y⟩
  simp [switch,refill]

theorem resample_cell (i : I × I) (H : Board I A → ℝ) :
    mean H = mean (fun W => mean (fun x => mean (fun y => H (refill W i x y)))) := by
  let e := (twice (A := A) i).toPerm
  have h := mean_comp e (fun U => H U.1)
  rw [mean_prod (fun U : Board I A × A × A => H U.1),mean_prod] at h
  simp only [mean_const] at h
  exact h.symm.trans (mean_congr fun _ => mean_prod _)

def atCell (W : Board I A) (i : I × I) := W.1 i.1 + W.2 i.2
def full (P : A → Prop) (W : Board I A) := ∀ i j, P (atCell W (i,j))

theorem all_cells (P : A → Prop) : density P ^ (Fintype.card I ^ 2) ≤
    density (full (I := I) P) := by
  have e : mean (fun x => mean (fun y => tag (P (x+y)))) = density P := by
    apply Eq.trans _ (mean_const (A := A) (density P))
    exact mean_congr fun x => mean_comp (Equiv.addLeft x) (fun t => tag (P t))
  rw [← e]
  apply (matrix (I := I) (fun x y => tag (P (x+y))) (fun _ _ => pos _)).trans_eq
  unfold density
  rw [mean_prod]
  exact mean_congr fun _ => mean_congr fun _ => by simp_rw [all_tag]; rfl

end QIso.Energy

