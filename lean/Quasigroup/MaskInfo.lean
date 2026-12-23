import Quasigroup.MaskStep
import Quasigroup.IidSum

/-! Information accounting for all digits at once. No independence
assumption is made between the target digits. Masks are a fresh vector. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law
namespace Law
variable {Ω Δ I G : Type*} [Fintype Ω] [Fintype Δ] [Fintype I] [DecidableEq I]
    [AddCommGroup G] (μ : Law Ω) (ν : Law Δ)

theorem noise_cond_first (X : Ω → G) (Y : Δ → G) :
    (μ.prod ν).cond (plus X Y) (fun w => X w.1) = ν.ent Y := by
  have hj : (μ.prod ν).joint (plus X Y) (fun w => X w.1) =
      (μ.prod ν).ent (fun w => (X w.1,Y w.2)) := by
    refine (μ.prod ν).change fun a b => ?_
    simp only [Prod.mk.injEq,plus]
    constructor
    · rintro ⟨h,hx⟩
      rw [hx] at h
      exact ⟨hx,add_left_cancel h⟩
    · rintro ⟨hx,hy⟩
      simp [hx,hy]
  rw [cond,hj,independence,ignore_right,add_sub_cancel_left]

theorem side_information {A B C D : Type*} (T : Ω → A) (U : Ω → B) (V : Ω → C)
    (W : Ω → D) (h₁ : Determines U V) (h₂ : Determines (fun w => (T w,W w)) V) :
    μ.ent V + μ.cond T U ≤ μ.ent T + μ.ent W := by
  have e : μ.joint T V ≤ μ.joint T W := by
    unfold joint
    apply μ.mono
    intro a b h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h, h₂ a b h⟩
  have hc := μ.cond_decreases T h₁
  unfold cond at hc
  rw [add_comm]
  exact (le_sub_iff_add_le.mp hc).trans (e.trans (μ.subadd _ _))

theorem compressed {H : Type*} [AddCommGroup H] (X : Ω → H) (Y : Δ → H) (f : H →+ G) :
    μ.ent (fun w => f (X w)) + ν.ent Y ≤
      (μ.prod ν).ent (plus X Y) + ν.ent (fun w => f (Y w)) := by
  let V (w : Ω × Δ) := f (X w.1)
  let W (w : Ω × Δ) := f (Y w.2)
  have dec : Determines (fun w => (plus X Y w,W w)) V := by
    intro a b he
    have e (w : Ω × Δ) : V w = f (plus X Y w) - W w := by
      dsimp [V,W,plus]; rw [map_add,add_sub_cancel_right]
    rw [e a,e b]
    exact congrArg (fun x : H × G => f x.1 - x.2) he
  have h := (μ.prod ν).side_information (plus X Y) (fun w => X w.1) V W
    (fun _ _ e => congrArg f e) dec
  unfold V W at h
  rwa [noise_cond_first,μ.ignore_right ν (fun w => f (X w)),μ.ignore_left ν (fun w => f (Y w))] at h

theorem mask_vector (X : Ω → I → G) (Y : Δ → I → G) (f : (I → G) →+ G) :
    μ.ent (fun w => f (X w)) + ν.ent Y ≤
      (∑ i, (μ.prod ν).ent (plus (fun w => X w i) (fun w => Y w i))) +
      ν.ent (fun w => f (Y w)) := by
  have ht := (μ.prod ν).vector_le (fun i => plus (fun w => X w i) (fun w => Y w i))
  exact (μ.compressed ν X Y f).trans (add_le_add ht le_rfl)

def digitMap (n : ℕ) : (Fin n → G) →+ G where
  toFun v := ∑ i : Fin n, (2^i.val : ℕ) • v i
  map_zero' := by simp
  map_add' x y := by simp [smul_add,sum_add_distrib]

theorem digit_entropy [Fintype G] (N : Prob G) (n : ℕ) :
    (N.draw.iid (Fin n)).ent (fun w => digitMap n (fun i => N.val (w i))) =
      (N.noise_sum n).entropy := by
  rw [← Prob.ent_of]
  change (Prob.ofVar (N.draw.iid (Fin n)) (fun w => ∑ i : Fin n, (2^i.val : ℕ) • N.val (w i))).entropy = _
  rw [Prob.sum_iid N.draw n (fun i a => (2^i.val : ℕ) • N.val a)]
  simp only [← Prob.scale_of,Prob.realize_of]
  rw [Prob.noise_sum,Fin.sum_univ_eq_sum_range (fun i => N.scale (2^i))]

/-- Combine marginal costs and a single entropy cost for the digit sum. -/
theorem all_digits [Fintype G] (N : Prob G) (L : ℕ) (X : Ω → Fin (L+1) → G)
    (charges : ∀ i, (Prob.ofVar μ (fun w => X w i) + N).entropy -
        N.entropy ≤ 3*N.increment) :
    μ.ent (fun w => digitMap (L+1) (X w)) ≤
      N.entropy + (3*(L+1:ℝ) + 4*L) * N.increment := by
  let ν := N.draw.iid (Fin (L+1))
  let Y (w : Fin (L+1) → Occupied N.p) (i : Fin (L+1)) := N.val (w i)
  have h := μ.mask_vector ν X Y (digitMap (L+1))
  have entY : ν.ent Y = ((L:ℝ)+1)*N.entropy := by
    simpa [Prob.draw_ent] using N.draw.vector_ent (fun _ : Fin (L+1) => N.val)
  have marg (i : Fin (L+1)) : Prob.ofVar ν (fun w => Y w i) = N :=
    (Prob.of_eq.mpr (N.draw.same_marginal i N.val)).trans (Prob.realize_of N)
  have ht (i : Fin (L+1)) :
      (μ.prod ν).ent (plus (fun w => X w i) (fun w => Y w i)) ≤
      N.entropy + 3*N.increment := by
    rw [← Prob.ent_of,← Prob.add_of,marg]
    linarith [charges i]
  have hs := sum_le_sum (s := univ) (fun i _ => ht i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hs
  rw [entY, digit_entropy N (L+1)] at h
  linarith [N.noise_sum_bound L]

end Law
end QIso.Entropy
