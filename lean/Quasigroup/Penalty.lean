import Quasigroup.Conditional
import Quasigroup.Ruzsa

/-! Exact cost of conditioning a variable in the Ruzsa penalty.
The second variable is a fresh independent sample. -/
namespace QIso.Entropy.Law
open Finset
open scoped Classical
noncomputable section
variable {Ω Δ A B G : Type*} [Fintype Ω] [Fintype Δ] [AddCommGroup G]
    (μ : Law Ω) (ν : Law Δ)

def splitFresh (Z : Ω → A) (a : Ω) (b : Δ) :
    Block Z a × Δ ≃ Block (fun w : Ω × Δ => Z w.1) (a,b) where
  toFun w := ⟨(w.1.val,w.2),w.1.property⟩
  invFun w := (⟨w.val.1,w.property⟩,w.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem fresh_mass (Z : Ω → A) (a : Ω) (b : Δ) :
    (μ.prod ν).atMass (fun w => Z w.1) (a,b) = μ.atMass Z a := by
  rw [atom, atom,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Z a = Z x
  · simp [hx, prod, ← mul_sum, ν.total]
  · simp [hx]

theorem fresh_p (Z : Ω → A) (a : Ω) (b : Δ) (t : Block Z a × Δ) :
    ((μ.given Z a).prod ν).p t =
    ((μ.prod ν).given (fun w => Z w.1) (a,b)).p (splitFresh Z a b t) := by
  change μ.p t.1 / μ.atMass Z a * ν.p t.2 =
    μ.p t.1 * ν.p t.2 / (μ.prod ν).atMass (fun w => Z w.1) (a,b)
  rw [fresh_mass,div_mul_eq_mul_div]

theorem fresh_cond (X : Ω × Δ → B) (Z : Ω → A) :
    (μ.prod ν).cond X (fun w => Z w.1) =
    μ.avg (fun a => ((μ.given Z a).prod ν).ent (fun w => X (w.1.val,w.2))) := by
  rw [cond_avg,avg_prod]
  refine μ.avg_congr fun a => ?_
  rw [← ν.avg_const (((μ.given Z a).prod ν).ent (fun w => X (w.1.val,w.2)))]
  refine ν.avg_congr fun b => ?_
  symm
  exact relabel _ _ (splitFresh Z a b) (μ.fresh_p ν Z a b) (fun _ _ => Iff.rfl)

theorem penalty_identity (X : Ω → G) (Y : Δ → G) (Z : Ω → A) :
    μ.avg (fun a => (μ.given Z a).dR ν (fun i => X i.val) Y) =
    μ.dR ν X Y + (1/2) * μ.info X Z -
      (μ.prod ν).info (minus X Y) (fun w => Z w.1) := by
  have hd (a : Ω) : (μ.given Z a).dR ν (fun i => X i.val) Y =
      ((μ.given Z a).prod ν).ent (fun w => minus X Y (w.1.val,w.2)) -
        (1/2) * ((μ.given Z a).ent (fun i => X i.val) + ν.ent Y) := by
    rw [dR]
    congr 1
    ring
  simp only [hd,avg_sub,avg_mul,avg_add,avg_const]
  rw [← fresh_cond,← cond_avg]
  unfold dR info
  ring

theorem info_pos (X : Ω → A) (Y : Ω → B) : 0 ≤ μ.info X Y :=
  sub_nonneg.mpr (μ.cond_bounds _ _).2

theorem penalty (X : Ω → G) (Y : Δ → G) (Z : Ω → A) :
    μ.avg (fun a => (μ.given Z a).dR ν (fun i => X i.val) Y) ≤
      μ.dR ν X Y + (1/2) * (μ.ent X - μ.cond X Z) := by
  rw [penalty_identity]
  exact sub_le_self _ ((μ.prod ν).info_pos _ _)

theorem penalty_neg (X : Ω → G) (Y : Δ → G) (Z : Ω → A) :
    μ.avg (fun a => (μ.given Z a).dR ν (fun i => -X i.val) Y) ≤
      μ.dR ν (-X) Y + (1/2) * (μ.ent X - μ.cond X Z) := by
  have he : μ.cond (-X) Z = μ.cond X Z := by
    rw [cond,cond]
    exact congrArg (· - μ.ent Z) (μ.change (fun _ _ => by simp))
  have hp := μ.penalty ν (-X) Y Z
  rw [neg,he] at hp
  exact hp

end
end QIso.Entropy.Law
