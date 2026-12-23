import Quasigroup.WindowOpt

/-! One conditional comparison at bounded word length. The fresh
reference sample is independent of both row histories. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω Δ G A B : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype Δ]
  (W : Window G) (μ : Law Ω) (ν : Law Δ)

def givenVar (X : Ω → G) (Z : Ω → A) (a : Ω) :=
  ofVar (μ.given Z a) (fun i => X i.val)

theorem cond_gap (X : Ω → G) (Y : Δ → G) (Z : Ω → A) (T : Δ → B) :
    (μ.prod ν).avg (fun w => W.gap (givenVar μ X Z w.1) (givenVar ν Y T w.2)) =
    (μ.prod ν).cond (W.see (plus X Y)) (fun w => (Z w.1,T w.2)) -
      (1/2) * (μ.cond (W.see X) Z + ν.cond (W.see Y) T) := by
  have h (w : Ω × Δ) : W.gap (givenVar μ X Z w.1) (givenVar ν Y T w.2) =
      ((μ.given Z w.1).prod (ν.given T w.2)).ent
        (fun u => W.see (plus X Y) (u.1.val,u.2.val)) -
      (1/2) * ((μ.given Z w.1).ent (fun i => W.see X i.val) +
        (ν.given T w.2).ent (fun j => W.see Y j.val)) := by
    rw [Window.gap,givenVar,givenVar,add_of,H_of,H_of,H_of]
    congr 1
    rw [one_div,div_eq_inv_mul]
    rfl
  simp_rw [h]
  rw [avg_sub,avg_mul,avg_add,μ.left_avg ν (fun a => (μ.given Z a).ent (fun i => W.see X i.val)),
    μ.right_avg ν (fun b => (ν.given T b).ent (fun j => W.see Y j.val)),
    ← μ.product_cond ν (W.see (plus X Y)) Z T,← μ.cond_avg (W.see X) Z,
    ← ν.cond_avg (W.see Y) T]

theorem penalty (X : Ω → G) (N : Prob G) (Z : Ω → A) :
    μ.avg (fun a => W.distance (givenVar μ X Z a) N) ≤
      W.distance (ofVar μ X) N + (1/2) * (μ.ent (W.see X) - μ.cond (W.see X) Z) := by
  let D := W.see (minus X N.val)
  have h (a : Ω) : W.distance (givenVar μ X Z a) N =
      ((μ.given Z a).prod N.draw).ent (fun w => D (w.1.val,w.2)) -
        (1/2) * ((μ.given Z a).ent (fun i => W.see X i.val) + W.H N) := by
    rw [Window.distance,givenVar]
    conv_lhs =>
      lhs
      rw [← realize_of N,Prob.add_neg,H_of]
    rw [H_of,one_div,div_eq_inv_mul]
    rfl
  simp only [h,avg_sub,avg_mul,avg_add,avg_const]
  rw [← μ.fresh_cond N.draw D Z,← μ.cond_avg (W.see X) Z,Window.distance]
  conv_rhs =>
    lhs
    lhs
    rw [← realize_of N,Prob.add_neg,H_of]
  rw [H_of]
  have he := ((μ.prod N.draw).cond_bounds D (fun w => Z w.1)).2
  unfold D at *
  linarith

theorem penalty_signed (X : Ω → G) (N : Prob G) (Z : Ω → A) (s : Bool)
    (hx : W.Fits X W.radius) :
    μ.avg (fun a => W.distance (Window.orient s (givenVar μ X Z a)) N) ≤
      W.distance (Window.orient s (ofVar μ X)) N +
        (1/2) * (μ.ent (W.see X) - μ.cond (W.see X) Z) := by
  cases s
  · exact W.penalty μ X N Z
  · have he : μ.cond (W.see (-X)) Z = μ.cond (W.see X) Z := by
      unfold Law.cond
      congr 1
      apply Law.change
      intro a b
      simp only [Prod.mk.injEq,see,Function.comp_apply,Pi.neg_apply,W.negate (hx a) (hx b)]
    have p := W.penalty μ (-X) N Z
    rw [he,W.neg_ent μ hx] at p
    simp only [Window.orient,if_true,givenVar,reflect_of]
    exact p

theorem column (X : Ω → G) (Y : Δ → G) (N : Prob G) (s : Bool) (Z : Ω → A) (T : Δ → B)
    {β : ℝ} (hb : 0 ≤ β) (hx : W.Fits X W.radius) (hy : W.Fits Y W.radius)
    (hmin : ∀ a b, W.bill (ofVar μ X) (ofVar ν Y) N s β ≤
      W.bill (givenVar μ X Z a) (givenVar ν Y T b) N s β) :
    (μ.prod ν).ent (W.see (plus X Y)) - (1+β) *
      ((μ.ent (W.see X) + ν.ent (W.see Y) -
        (μ.cond (W.see X) Z + ν.cond (W.see Y) T))/2) ≤
      (μ.prod ν).cond (W.see (plus X Y)) (fun w => (Z w.1,T w.2)) := by
  have hh := (μ.prod ν).avg_mono (fun w => hmin w.1 w.2)
  rw [avg_const] at hh
  unfold bill at hh
  rw [avg_add,avg_mul,avg_add,
    μ.left_avg ν (fun a => W.distance (Window.orient s (givenVar μ X Z a)) N),
    μ.right_avg ν (fun b => W.distance (Window.orient (!s) (givenVar ν Y T b)) N),
    W.cond_gap μ ν X Y Z T, Window.gap,add_of,H_of,H_of,H_of] at hh
  have hw := mul_le_mul_of_nonneg_left (add_le_add (W.penalty_signed μ X N Z s hx)
    (W.penalty_signed ν Y N T (!s) hy)) hb
  linarith

end QIso.Entropy.Window
