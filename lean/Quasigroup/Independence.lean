import Quasigroup.Information
import Mathlib.Data.Fintype.Prod

/-! Independent laws, relabellings, and entropy of joint observations. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section

variable {Ω Δ Λ A B : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ]
  (μ : Law Ω) (ν : Law Δ)

def prod : Law (Ω × Δ) where
  p x := μ.p x.1 * ν.p x.2
  pos x := mul_pos (μ.pos _) (ν.pos _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum, μ.total, ν.total]

theorem avg_prod (f : Ω × Δ → ℝ) :
    (μ.prod ν).avg f = μ.avg (fun x => ν.avg (fun y => f (x,y))) := by
  rw [avg, Fintype.sum_prod_type]
  simp only [prod, avg, mul_sum, mul_assoc]

theorem at_pair (X : Ω → A) (Y : Δ → B) (w : Ω × Δ) :
    (μ.prod ν).atMass (fun t => (X t.1,Y t.2)) w =
    μ.atMass X w.1 * ν.atMass Y w.2 := by
  simp only [atom, Fintype.sum_prod_type, sum_mul, mul_sum, prod, Prod.mk.injEq]
  rw [sum_comm (s := (univ : Finset Δ))]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  split_ifs <;> simp_all

theorem independence (X : Ω → A) (Y : Δ → B) :
    (μ.prod ν).ent (fun w => (X w.1,Y w.2)) = μ.ent X + ν.ent Y := by
  rw [formula, avg_prod, formula, formula]
  have h (x : Ω) (y : Δ) :
      Real.log ((μ.prod ν).atMass (fun w => (X w.1,Y w.2)) (x,y)) =
        Real.log (μ.atMass X x) + Real.log (ν.atMass Y y) := by
    rw [at_pair, Real.log_mul (μ.atom_pos _ x).ne' (ν.atom_pos _ y).ne']
  simp only [h, avg_add, avg_const]
  ring

theorem ignore_right (X : Ω → A) :
    (μ.prod ν).ent (fun w => X w.1) = μ.ent X := by
  have h := μ.independence ν X (fun _ => ())
  rw [constant, add_zero] at h
  exact ((μ.prod ν).change (Y := fun w => (X w.1,())) (fun x y => by simp)).trans h

theorem ignore_left (Y : Δ → A) :
    (μ.prod ν).ent (fun w => Y w.2) = ν.ent Y := by
  have h := μ.independence ν (fun _ => ()) Y
  rw [constant, zero_add] at h
  exact ((μ.prod ν).change (Y := fun w => ((),Y w.2)) (fun x y => by simp)).trans h

theorem conditional_right (X : Ω → A) (Y : Δ → B) :
    (μ.prod ν).cond (fun w => X w.1) (fun w => Y w.2) = μ.ent X := by
  rw [cond,joint,independence,ignore_left, add_sub_cancel_right]

theorem conditional_left (X : Ω → A) (Y : Δ → B) :
    (μ.prod ν).cond (fun w => Y w.2) (fun w => X w.1) = ν.ent Y := by
  rw [cond,swap,joint,independence,ignore_right, add_sub_cancel_left]

theorem relabel (e : Ω ≃ Δ) (he : ∀ x, μ.p x = ν.p (e x)) {X : Ω → A} {Y : Δ → B}
    (h : ∀ x y, X x = X y ↔ Y (e x) = Y (e y)) :
    μ.ent X = ν.ent Y := by
  rw [formula, formula]
  congr 2
  apply Fintype.sum_equiv e
  intro x
  dsimp only
  rw [he, atom, atom]
  rw [Fintype.sum_equiv e _ (fun y => if Y (e x) = Y y then ν.p y else 0)
    (fun y => by simp only [h, he])]

theorem exchange (X : Ω × Δ → A) :
    (μ.prod ν).ent X = (ν.prod μ).ent (fun w => X (w.2,w.1)) := by
  apply relabel _ _ (Equiv.prodComm Ω Δ) (fun _ => mul_comm _ _)
  exact fun _ _ => Iff.rfl

theorem regroup (τ : Law Λ) (X : (Ω × Δ) × Λ → A) :
    ((μ.prod ν).prod τ).ent X = (μ.prod (ν.prod τ)).ent (fun w => X ((w.1,w.2.1),w.2.2)) := by
  apply relabel _ _ (Equiv.prodAssoc Ω Δ Λ) (fun _ => mul_assoc _ _ _)
  exact fun _ _ => Iff.rfl

end
end QIso.Entropy.Law
