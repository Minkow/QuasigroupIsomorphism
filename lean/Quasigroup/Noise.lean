import Quasigroup.Convolution

/-! Diminishing returns for independent noise, contraction under
scaling even for a noninjective scalar, and the two-copy mask bound. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law
namespace Law
variable {G Ω Δ Λ : Type*} [AddCommGroup G] [Fintype Ω] [Fintype Δ] [Fintype Λ]
  (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)

/-- The two observations reconstruct the three inputs and share their sum. -/
theorem noise_submod (X : Ω → G) (Y : Δ → G) (Z : Λ → G) :
    ((μ.prod ν).prod τ).ent (plus (plus X Y) Z) + ν.ent Y ≤
      (μ.prod ν).ent (plus X Y) + (ν.prod τ).ent (plus Y Z) := by
  let base := (μ.prod ν).prod τ
  let U (w : (Ω × Δ) × Λ) := (plus X Y w.1,Z w.2)
  let V (w : (Ω × Δ) × Λ) := (X w.1.1,Y w.1.2+Z w.2)
  let S := plus (plus X Y) Z
  have hU : Determines U S := fun x y he => congrArg (fun a : G × G => a.1 + a.2) he
  have hV : Determines V S := by
    intro x y he
    simpa only [S,V,plus,add_assoc] using congrArg (fun a : G × G => a.1 + a.2) he
  have subs := base.submod hU hV
  have hj : base.joint U V = base.ent (fun w => ((X w.1.1,Y w.1.2),Z w.2)) := by
    apply base.change
    intro a b
    simp only [Prod.mk.injEq,U,V,plus]
    constructor
    · rintro ⟨⟨e,hz⟩,hx,_⟩
      rw [hx] at e
      exact ⟨⟨hx,add_left_cancel e⟩,hz⟩
    · rintro ⟨⟨hx,hy⟩,hz⟩
      simp [hx,hy,hz]
  have hv : base.ent V = μ.ent X + (ν.prod τ).ent (plus Y Z) := by
    rw [μ.regroup ν τ V]
    exact μ.independence _ X (plus Y Z)
  have hu : base.ent U = (μ.prod ν).ent (plus X Y) + τ.ent Z :=
    (μ.prod ν).independence τ _ _
  rw [hj,hu,hv,(μ.prod ν).independence τ (fun w => (X w.1,Y w.2)) Z,
    μ.independence ν X Y] at subs
  unfold base S at subs
  linarith

theorem gain_info (X : Ω → G) (Y : Δ → G) :
    (μ.prod ν).ent (plus X Y) - μ.ent X =
      (μ.prod ν).info (fun w => Y w.2) (plus X Y) := by
  rw [info_symm,info,noise_cond]

theorem scaled_gain (X : Ω → G) (Y : Δ → G) (n : ℕ) :
    (μ.prod ν).ent (plus (fun x => n • X x) (fun y => n • Y y)) -
        μ.ent (fun x => n • X x) ≤ (μ.prod ν).ent (plus X Y) - μ.ent X := by
  rw [gain_info,gain_info]
  apply le_trans _ ((μ.prod ν).data_processing (fun w => Y w.2)
    (Y := plus X Y) (Z := plus (fun x => n • X x) (fun y => n • Y y))
    (fun a b he => by simpa [plus, smul_add] using congrArg (n • ·) he))
  rw [info_symm,info_symm (μ.prod ν) (fun w => Y w.2)]
  exact (μ.prod ν).data_processing _ (fun _ _ h => congrArg (n • ·) h)
end Law

namespace Prob
variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem diminishing (X Y Z : Prob G) :
    (X+Y+Z).entropy - (X+Y).entropy ≤ (Y+Z).entropy - Y.entropy := by
  rw [← realize_of X,← realize_of Y,← realize_of Z,add_of,add_of,add_of]
  simp only [ent_of]
  linarith [X.draw.noise_submod Y.draw Z.draw X.val Y.val Z.val]

theorem scaled_gain (X Y : Prob G) (n : ℕ) :
    (X.scale n + Y.scale n).entropy - (X.scale n).entropy ≤ (X+Y).entropy - X.entropy := by
  rw [← realize_of X,← realize_of Y,scale_of,scale_of,add_of,add_of,ent_of,ent_of,ent_of,ent_of]
  exact Law.scaled_gain _ _ _ _ _

def increment (N : Prob G) := (N+N).entropy - N.entropy

theorem inc_nonneg (N : Prob G) : 0 ≤ N.increment := sub_nonneg.mpr (N.noise N)

theorem three (N : Prob G) : (N+N+N).entropy ≤ N.entropy + 2*N.increment := by
  unfold increment
  linarith [N.diminishing N N]

theorem reflected (N : Prob G) :
    (N+N.reflect).entropy ≤ N.entropy + 2*N.increment := by
  have h := N.self_le N
  unfold distance gap at h
  unfold increment
  linarith

/-- S appears twice. The application of triangle uses the correlated
pair (R+S,-S), with an independent third copy of law -N. -/
theorem twice (N : Prob G) :
    (N+N.scale 2).entropy ≤ N.entropy + 4*N.increment := by
  let μ := N.draw
  let X := N.val
  let W := ofVar μ X
  have ew : W = N := realize_of N
  let S : Occupied N.p × Occupied N.p → G := fun w => X w.2
  have hs : ofVar (μ.prod μ) S = W := of_eq.mpr fun f => μ.right_avg μ (f ∘ X)
  have h := (μ.prod μ).triangle μ (plus X X) (-S) (-X)
  have ht : plus X X - -S = plus X (fun i => (2:ℕ) • X i) := by
    funext w
    simp [S,plus,two_nsmul,add_assoc]
  rw [ht,Law.neg] at h
  have h₁ : (μ.prod μ).ent (plus X (fun i => (2:ℕ) • X i)) = (W+W.scale 2).entropy := by
    rw [show W = ofVar μ X by rfl,scale_of,add_of,ent_of]
  have h₂ : ((μ.prod μ).prod μ).ent (minus (plus X X) (-X)) = (W+W+W).entropy := by
    rw [← ent_of,← add_neg,← reflect_of,reflect_twice,← add_of]
  have h₃ : ((μ.prod μ).prod μ).ent (minus (-S) (-X)) = (W+W.reflect).entropy := by
    rw [← ent_of,← add_neg,← reflect_of μ X,reflect_twice,← reflect_of,hs]
    change (W.reflect + W).entropy = _
    rw [add_comm]
  have h₄ : μ.ent X = W.entropy := (ent_of _ _).symm
  rw [h₁,h₂,h₃,h₄,ew] at h
  linarith [N.three,N.reflected]

end Prob
end QIso.Entropy
