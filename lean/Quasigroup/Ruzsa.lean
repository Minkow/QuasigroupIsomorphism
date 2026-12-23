import Quasigroup.Independence
import Mathlib.Tactic.Abel

/-! Entropic differences on independent copies. The triangle with a
fresh third variable is stronger than the independent-input version. -/
namespace QIso.Entropy.Law
open Finset
noncomputable section
variable {Ω Δ Λ G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ] [AddCommGroup G]
    (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

def plus (X : Ω → G) (Y : Δ → G) (w : Ω × Δ) := X w.1 + Y w.2
def minus (X : Ω → G) (Y : Δ → G) (w : Ω × Δ) := X w.1 - Y w.2
def dR (X : Ω → G) (Y : Δ → G) :=
  (μ.prod ν).ent (minus X Y) - (μ.ent X + ν.ent Y)/2
def dPlus (X : Ω → G) (Y : Δ → G) :=
  (μ.prod ν).ent (plus X Y) - (μ.ent X + ν.ent Y)/2

theorem neg (X : Ω → G) : μ.ent (-X) = μ.ent X :=
  μ.change fun _ _ => by simp

theorem plus_comm (X : Ω → G) (Y : Δ → G) :
    (μ.prod ν).ent (plus X Y) = (ν.prod μ).ent (plus Y X) := by
  rw [exchange]
  exact (ν.prod μ).change fun _ _ => by simp [plus, add_comm]

theorem dR_comm (X : Ω → G) (Y : Δ → G) : μ.dR ν X Y = ν.dR μ Y X := by
  unfold dR
  rw [exchange, add_comm (μ.ent X)]
  congr 1
  refine (ν.prod μ).change fun a b => ?_
  dsimp [minus]
  rw [← neg_inj, neg_sub, neg_sub]

theorem plus_minus (X : Ω → G) (Y : Δ → G) : μ.dPlus ν X Y = μ.dR ν X (-Y) := by
  have he : minus X (-Y) = plus X Y := by funext w; simp [minus,plus]
  rw [dPlus,dR,neg,he]

theorem noise_cond (X : Ω → G) (Y : Δ → G) :
    (μ.prod ν).cond (plus X Y) (fun w => Y w.2) = μ.ent X := by
  rw [cond, ignore_left]
  have he : (μ.prod ν).joint (plus X Y) (fun w => Y w.2) =
      (μ.prod ν).ent (fun w => (X w.1,Y w.2)) := by
    refine (μ.prod ν).change fun x y => ?_
    simp only [plus, Prod.mk.injEq]
    constructor
    · rintro ⟨a,b⟩
      rw [b] at a
      exact ⟨add_right_cancel a,b⟩
    · rintro ⟨a,b⟩
      rw [a,b]; simp
  rw [he,independence,add_sub_cancel_right]

theorem noise (X : Ω → G) (Y : Δ → G) : μ.ent X ≤ (μ.prod ν).ent (plus X Y) :=
  (μ.noise_cond ν X Y).symm.le.trans ((μ.prod ν).cond_bounds _ _).2

theorem noise_neg (X : Ω → G) (Y : Δ → G) : μ.ent X ≤ (μ.prod ν).ent (minus X Y) := by
  have he : minus X Y = plus X (-Y) := by funext w; simp [minus,plus,sub_eq_add_neg]
  rw [he]; exact μ.noise ν X (-Y)

theorem gap (X : Ω → G) (Y : Δ → G) : |μ.ent X - ν.ent Y| ≤ 2 * μ.dR ν X Y := by
  have h₁ := μ.noise_neg ν X Y
  have h₂ := ν.noise_neg μ Y X
  have h₃ := μ.dR_comm ν X Y
  unfold dR at *
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem dR_nonneg (X : Ω → G) (Y : Δ → G) : 0 ≤ μ.dR ν X Y := by
  linarith [abs_nonneg (μ.ent X - ν.ent Y), μ.gap ν X Y]

theorem dPlus_nonneg (X : Ω → G) (Y : Δ → G) : 0 ≤ μ.dPlus ν X Y := by
  rw [plus_minus]
  exact dR_nonneg _ _ _ _

theorem triangle (X Y : Ω → G) (Z : Δ → G) :
    μ.ent (X-Y) + ν.ent Z ≤ (μ.prod ν).ent (minus X Z) + (μ.prod ν).ent (minus Y Z) := by
  let T (w : Ω × Δ) := w.1
  let D (w : Ω × Δ) := (X - Y) w.1
  let V (w : Ω × Δ) := (minus X Z w,minus Y Z w)
  have h₁ : Determines V D := by
    intro a b h
    have hx (w : Ω × Δ) : D w = (V w).1 - (V w).2 := by
      dsimp [D,V,minus]; abel
    rw [hx, h, ← hx]
  have h₂ : Determines T D := fun _ _ h => congrArg (X-Y) h
  have h₃ : (μ.prod ν).cond V T = ν.ent Z := by
    have he : (μ.prod ν).joint V T = (μ.prod ν).ent (fun w => (w.1,Z w.2)) := by
      refine (μ.prod ν).change fun a b => ?_
      simp only [V,T,minus,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h,_⟩,he⟩
        rw [he] at h
        exact ⟨he, sub_right_injective h⟩
      · rintro ⟨ha,hz⟩
        simp [ha,hz]
    unfold cond
    rw [he]
    change (μ.prod ν).ent (fun w => (id w.1, Z w.2)) - (μ.prod ν).ent (fun w => id w.1) = _
    rw [μ.independence ν id Z, μ.ignore_right ν id]
    ring
  have h := (μ.prod ν).triangle_core (minus X Z) (minus Y Z) T D h₁ h₂
  change (μ.prod ν).ent D + (μ.prod ν).cond V T ≤ _ at h
  rw [h₃] at h
  unfold D at h
  rwa [ignore_right] at h

theorem triangle_indep (X : Ω → G) (Y : Δ → G) (Z : Λ → G) :
    μ.dR ν X Y ≤ μ.dR τ X Z + τ.dR ν Z Y := by
  let E := (μ.prod ν).prod τ
  have hx : E.ent (minus (fun w : Ω × Δ => X w.1) Z) = (μ.prod τ).ent (minus X Z) := by
    let e : (Ω × Δ) × Λ ≃ (Ω × Λ) × Δ :=
      { toFun w := ((w.1.1,w.2),w.1.2)
        invFun w := ((w.1.1,w.2),w.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← (μ.prod τ).ignore_right ν (minus X Z)]
    exact relabel _ _ e (fun w => mul_right_comm _ _ _) (fun _ _ => Iff.rfl)
  have hy : E.ent (minus (fun w : Ω × Δ => Y w.2) Z) = (ν.prod τ).ent (minus Y Z) := by
    rw [← μ.ignore_left (ν.prod τ) (minus Y Z)]
    exact μ.regroup ν τ _
  have h := (μ.prod ν).triangle τ (fun w => X w.1) (fun w => Y w.2) Z
  change (μ.prod ν).ent (minus X Y) + _ ≤ E.ent _ + E.ent _ at h
  rw [hx,hy] at h
  rw [τ.dR_comm]
  unfold dR
  linarith

theorem self_bound (X : Ω → G) (Y : Δ → G) : μ.dR μ X X ≤ 2 * μ.dPlus ν X Y := by
  rw [plus_minus,two_mul]
  exact (μ.triangle_indep μ ν X X (-Y)).trans_eq (by rw [μ.dR_comm ν])

end
end QIso.Entropy.Law
