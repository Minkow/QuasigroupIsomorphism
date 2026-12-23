import Quasigroup.Penalty

/-! The conditional column estimate in the projection argument.
The signs in the two regularizers are allowed to differ. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section
variable {Ω Δ Λ A B G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [AddCommGroup G]
    (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

def orient (s : Bool) (X : Ω → G) := if s then -X else X

def cost (X : Ω → G) (N : Λ → G) (s : Bool) := μ.dR τ (orient s X) N
def score (X : Ω → G) (Y : Δ → G) (N : Λ → G) (s t : Bool) (β : ℝ) :=
  μ.dPlus ν X Y + β * (μ.cost τ X N s + ν.cost τ Y N t)

theorem cost_bound (X : Ω → G) (N : Λ → G) (s : Bool) (Z : Ω → A) :
    μ.avg (fun a => (μ.given Z a).cost τ (fun i => X i.val) N s) ≤
      μ.cost τ X N s + (1/2) * (μ.ent X - μ.cond X Z) := by
  cases s
  · exact μ.penalty τ X N Z
  · exact μ.penalty_neg τ X N Z

theorem left_avg (f : Ω → ℝ) : (μ.prod ν).avg (fun w => f w.1) = μ.avg f := by
  rw [avg_prod]
  simp only [avg_const]

theorem right_avg (g : Δ → ℝ) : (μ.prod ν).avg (fun w => g w.2) = ν.avg g := by
  rw [avg_prod]
  simp only [avg_const]

theorem conditioned_plus (X : Ω → G) (Y : Δ → G) (Z : Ω → A) (T : Δ → B) :
    (μ.prod ν).avg (fun w => (μ.given Z w.1).dPlus (ν.given T w.2)
      (fun i => X i.val) (fun j => Y j.val)) =
    (μ.prod ν).cond (plus X Y) (fun w => (Z w.1,T w.2)) -
      (1/2) * (μ.cond X Z + ν.cond Y T) := by
  have h (w : Ω × Δ) : (μ.given Z w.1).dPlus (ν.given T w.2)
      (fun i => X i.val) (fun j => Y j.val) =
      ((μ.given Z w.1).prod (ν.given T w.2)).ent
        (fun u => plus X Y (u.1.val,u.2.val)) -
      (1/2) * ((μ.given Z w.1).ent (fun i => X i.val) +
        (ν.given T w.2).ent (fun j => Y j.val)) := by
    rw [dPlus]
    congr 1
    ring
  simp_rw [h]
  rw [avg_sub, avg_mul, avg_add, μ.left_avg ν (fun a => (μ.given Z a).ent (fun i => X i.val)),
    μ.right_avg ν (fun b => (ν.given T b).ent (fun j => Y j.val)),
    ← μ.product_cond ν (plus X Y) Z T, ← μ.cond_avg X Z, ← ν.cond_avg Y T]

/-- Minimality is used only against a conditional pair on the same supports.
This is where the loss 1/b enters the doubling recurrence. -/
theorem column (X : Ω → G) (Y : Δ → G) (N : Λ → G) (s t : Bool)
    (Z : Ω → A) (T : Δ → B) {β : ℝ} (hb : 0 ≤ β)
    (hmin : ∀ a b, μ.score ν τ X Y N s t β ≤
      (μ.given Z a).score (ν.given T b) τ (fun i => X i.val) (fun j => Y j.val) N s t β) :
    (μ.prod ν).ent (plus X Y) - (1+β) *
      ((μ.ent X + ν.ent Y - (μ.cond X Z + ν.cond Y T))/2) ≤
      (μ.prod ν).cond (plus X Y) (fun w => (Z w.1,T w.2)) := by
  have hh := (μ.prod ν).avg_mono (fun w => hmin w.1 w.2)
  rw [avg_const] at hh
  unfold score at hh
  rw [avg_add, avg_mul, avg_add, μ.left_avg ν (fun a => (μ.given Z a).cost τ (fun i => X i.val) N s),
    μ.right_avg ν (fun b => (ν.given T b).cost τ (fun j => Y j.val) N t),
    μ.conditioned_plus ν X Y Z T] at hh
  have hw := mul_le_mul_of_nonneg_left (add_le_add (μ.cost_bound τ X N s Z)
    (ν.cost_bound τ Y N t T)) hb
  unfold dPlus at hh
  linarith

end
end QIso.Entropy.Law
