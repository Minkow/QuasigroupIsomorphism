import Quasigroup.ArrayLaw
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Distribution tables include zero entries. All observations on the
underlying probability spaces still have positive input weights. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Law
variable {Ω Δ Λ Γ A B C : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [Fintype Γ]
  (μ : Law Ω) (ν : Law Δ) (τ : Law Λ) (ρ : Law Γ)

def dist (X : Ω → A) (a : A) : ℝ := μ.avg fun x => if a = X x then 1 else 0

theorem dist_eq (X : Ω → A) (a : A) :
    μ.dist X a = ∑ x, if a = X x then μ.p x else 0 := by simp [dist, avg, mul_ite]

theorem dist_atom (X : Ω → A) (x : Ω) : μ.dist X (X x) = μ.atMass X x := by
  rw [dist_eq,atom]

theorem dist_nonneg (X : Ω → A) (a : A) : 0 ≤ μ.dist X a := by
  rw [dist_eq]
  exact sum_nonneg fun i _ => by split <;> [exact (μ.pos i).le; exact le_rfl]

theorem dist_pos (X : Ω → A) (x : Ω) : 0 < μ.dist X (X x) :=
  (μ.dist_atom X x).symm ▸ μ.atom_pos X x

theorem dist_zero {X : Ω → A} {a : A} (ha : ∀ x, a ≠ X x) : μ.dist X a = 0 := by
  simp [dist_eq,ha]

theorem dist_fiber (X : Ω → A) (a : A) : μ.dist X a = ∑ x with X x = a, μ.p x := by
  rw [dist_eq,sum_filter]
  exact sum_congr rfl fun _ _ => by simp [eq_comm]

theorem avg_dist [Fintype A] (X : Ω → A) (f : A → ℝ) :
    μ.avg (fun x => f (X x)) = ∑ a, μ.dist X a * f a := by
  simp only [dist_eq,sum_mul]
  rw [sum_comm (s := (univ : Finset A))]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

theorem dist_sum [Fintype A] (X : Ω → A) : ∑ a, μ.dist X a = 1 := by
  simpa using (μ.avg_dist X (fun _ => 1)).symm

def shannon [Fintype A] (p : A → ℝ) := (∑ a, Real.negMulLog (p a)) / Real.log 2

theorem distribution_entropy [Fintype A] (X : Ω → A) : μ.ent X = shannon (μ.dist X) := by
  rw [formula]
  simp_rw [← dist_atom]
  rw [μ.avg_dist X (fun a => Real.log (μ.dist X a)), shannon, ← sum_neg_distrib]
  simp only [Real.negMulLog_eq_neg]

theorem continuous_shannon (A : Type*) [Fintype A] : Continuous (shannon (A := A)) := by
  unfold shannon
  fun_prop

def conv [Fintype A] [Fintype B] (f : A → B → C) (p : A → ℝ) (q : B → ℝ) (c : C) :=
  ∑ x, p x * ∑ y, q y * (if c = f x y then (1:ℝ) else 0)

theorem dist_map₂ [Fintype A] [Fintype B] (X : Ω → A) (Y : Δ → B) (f : A → B → C) :
    (μ.prod ν).dist (fun w => f (X w.1) (Y w.2)) = conv f (μ.dist X) (ν.dist Y) := by
  funext c
  rw [dist,avg_prod,μ.avg_dist X (fun x => ν.avg (fun j => if c = f x (Y j) then 1 else 0))]
  exact sum_congr rfl fun x _ => congrArg (μ.dist X x * ·)
    (ν.avg_dist Y (fun y => if c = f x y then 1 else 0))

theorem continuous_conv [Fintype A] [Fintype B] (f : A → B → C) :
    Continuous (fun u : (A → ℝ) × (B → ℝ) => conv f u.1 u.2) := by
  apply continuous_pi
  intro c
  unfold conv
  fun_prop

/-- Equality in law does not require the same sample space or the same support type. -/
def Same (X : Ω → A) (Y : Δ → A) : Prop :=
  ∀ f : A → ℝ, μ.avg (fun x => f (X x)) = ν.avg (fun y => f (Y y))

variable {μ ν τ ρ} {X : Ω → A} {Y : Δ → A} {Z : Λ → A} {U : Λ → B} {V : Γ → B}

theorem same_refl (μ : Law Ω) (X : Ω → A) : μ.Same μ X X := fun _ => rfl
theorem Same.symm (h : μ.Same ν X Y) : ν.Same μ Y X := fun f => (h f).symm
theorem Same.trans (h : μ.Same ν X Y) (g : ν.Same τ Y Z) : μ.Same τ X Z :=
  fun f => (h f).trans (g f)
theorem Same.map (h : μ.Same ν X Y) (f : A → B) :
    μ.Same ν (fun w => f (X w)) (fun w => f (Y w)) := fun g => h (g ∘ f)

theorem Same.map₂ (h : μ.Same ν X Y) (k : τ.Same ρ U V) (f : A → B → C) :
    (μ.prod τ).Same (ν.prod ρ) (fun w => f (X w.1) (U w.2))
      (fun w => f (Y w.1) (V w.2)) := by
  intro g
  rw [avg_prod,avg_prod,h (fun x => τ.avg fun y => g (f x (U y)))]
  exact ν.avg_congr fun x => k (fun y => g (f (Y x) y))

theorem Same.dist (h : μ.Same ν X Y) : μ.dist X = ν.dist Y :=
  funext fun a => h (fun x => if a = x then 1 else 0)

theorem same_of_dist [Fintype A] (h : μ.dist X = ν.dist Y) : μ.Same ν X Y := by
  intro f
  rw [avg_dist,avg_dist,h]

theorem Same.ent (h : μ.Same ν X Y) : μ.ent X = ν.ent Y := by
  rw [formula, formula]
  simp_rw [← dist_atom, h.dist]
  rw [h (fun a => Real.log (ν.dist Y a))]

theorem same_marginal {I : Type*} [Fintype I] [DecidableEq I] (μ : Law Ω)
    (i : I) (X : Ω → A) : (μ.iid I).Same μ (fun w => X (w i)) X :=
  fun f => μ.marginal i (f ∘ X)

end QIso.Entropy.Law
