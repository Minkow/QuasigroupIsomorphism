import Quasigroup.WindowMasks

/-! Information compression for observed digits. No assumption of
independence of the individual coefficients or target digits. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G Ω Δ : Type*} [AddCommGroup G] (W : Window G)
  {r s n : ℕ}

def vector (v : Fin n → G) := fun i => W.view (v i)
def code (v : Fin n → G) := W.view (digitMap n v)
def bounded (v : Fin n → G) (r : ℕ) := ∀ i, W.size (v i) ≤ r

theorem code_size {v : Fin n → G} (h : W.bounded v r) : W.size (digitMap n v) ≤ n*r := by
  have e := W.uniform_sum univ (fun i : Fin n => (2^i.val : ℕ) • v i) (r := r)
    (fun i _ => (W.scale _ _).trans (h i))
  simpa only [card_univ,Fintype.card_fin] using e

theorem code_eq {u v : Fin n → G} (hu : W.bounded u r) (hv : W.bounded v r)
    (h : W.vector u = W.vector v) (small : r ≤ W.radius) (cap : n*r ≤ W.radius) :
    W.code u = W.code v := by
  apply W.sum_eq univ (fun i : Fin n => (2^i.val : ℕ) • u i)
    (fun i => (2^i.val : ℕ) • v i) (r := r) (by simpa using cap)
  · exact fun i _ => (W.scale _ _).trans (hu i)
  · exact fun i _ => (W.scale _ _).trans (hv i)
  · exact fun i _ => W.linear _ _ _ ((hu i).trans small) ((hv i).trans small) (congrFun h i)

theorem decode {x y u v : Fin n → G}
    (hx : W.bounded x r) (hy : W.bounded y r) (hu : W.bounded u s) (hv : W.bounded v s)
    (small : r+s ≤ W.radius) (cap : n*(r+s) ≤ W.radius)
    (h : W.vector (x+u) = W.vector (y+v)) (g : W.code u = W.code v) :
    W.code x = W.code y := by
  have hx' : W.bounded (x+u) (r+s) := fun i =>
    (W.add _ _).trans (Nat.add_le_add (hx i) (hu i))
  have hy' : W.bounded (y+v) (r+s) := fun i =>
    (W.add _ _).trans (Nat.add_le_add (hy i) (hv i))
  have e := W.code_eq hx' hy' h small cap
  unfold code at e
  rw [map_add,map_add] at e
  rw [Nat.mul_add] at cap
  exact (W.remove ((W.code_size hx).trans (by omega)) ((W.code_size hy).trans (by omega))
    ((W.code_size hu).trans (by omega)) ((W.code_size hv).trans (by omega)) g).mp e

variable [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ)

theorem compressed {X : Ω → Fin n → G} {Y : Δ → Fin n → G}
    (hx : ∀ a, W.bounded (X a) r) (hy : ∀ b, W.bounded (Y b) s)
    (small : r+s ≤ W.radius) (cap : n*(r+s) ≤ W.radius) :
    μ.ent (fun w => W.code (X w)) + ν.ent (fun w => W.vector (Y w)) ≤
      (μ.prod ν).ent (fun w => W.vector (plus X Y w)) + ν.ent (fun w => W.code (Y w)) := by
  let T (w : Ω × Δ) := W.vector (plus X Y w)
  let U (w : Ω × Δ) := X w.1
  let V (w : Ω × Δ) := W.code (X w.1)
  let B (w : Ω × Δ) := W.code (Y w.2)
  have side : Determines (fun w => (T w,B w)) V := fun a b h =>
    W.decode (hx a.1) (hx b.1) (hy a.2) (hy b.2) small cap
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  have condT : (μ.prod ν).cond T U = ν.ent (fun w => W.vector (Y w)) := by
    have he : (μ.prod ν).joint T U =
        (μ.prod ν).ent (fun w => (X w.1,W.vector (Y w.2))) := by
      apply Law.change
      intro a b
      simp only [T,U,plus,Prod.mk.injEq]
      by_cases e : X a.1 = X b.1
      · rw [e]
        simp only [true_and,and_true,vector,funext_iff,Pi.add_apply]
        apply forall_congr'
        intro i
        rw [add_comm (X b.1 i),add_comm (X b.1 i)]
        exact W.translate _ _ _ ((hy _ _).trans (by omega)) ((hy _ _).trans (by omega))
          ((hx _ _).trans (by omega))
      · simp [e]
    unfold Law.cond U at *
    rw [he,μ.independence ν X (fun w => W.vector (Y w)),ignore_right,add_sub_cancel_left]
  have h := (μ.prod ν).side_information T U V B (fun _ _ he => congrArg W.code he) side
  rw [condT] at h
  unfold V B at h
  rwa [μ.ignore_right ν (fun w => W.code (X w)),μ.ignore_left ν (fun w => W.code (Y w))] at h

variable [Fintype G]

theorem digit_entropy (N : Prob G) (n : ℕ) :
    (N.draw.iid (Fin n)).ent (fun w => W.code (fun i => N.val (w i))) =
      W.H (N.noise_sum n) := by
  let F (w : Fin n → Occupied N.p) := ∑ i : Fin n, (2^i.val : ℕ) • N.val (w i)
  change (N.draw.iid (Fin n)).ent (W.see F) = _
  rw [← H_of]
  unfold F
  rw [Prob.sum_iid N.draw n (fun i a => (2^i.val : ℕ) • N.val a)]
  simp only [← Prob.scale_of,Prob.realize_of]
  rw [Prob.noise_sum,Fin.sum_univ_eq_sum_range (fun i => N.scale (2^i))]

theorem all_digits (N : Prob G) (L : ℕ) (X : Ω → Fin (L+1) → G)
    (hx : ∀ a, W.bounded (X a) r) (hn : W.Short N s)
    (small : r+s ≤ W.radius) (cap : (L+1)*(r+s) ≤ W.radius)
    (noiseCap : (L+2)*s ≤ W.radius)
    (charges : ∀ i, W.H (ofVar μ (fun w => X w i) + N) - W.H N ≤ 3*W.increment N) :
    μ.ent (fun w => W.code (X w)) ≤
      W.H N + (3*(L+1:ℝ) + 4*L) * W.increment N := by
  let ν := N.draw.iid (Fin (L+1))
  let Y (w : Fin (L+1) → Occupied N.p) (i : Fin (L+1)) := N.val (w i)
  have h := W.compressed μ ν (Y := Y) hx (fun w i => hn (w i)) small cap
  have entY : ν.ent (fun w => W.vector (Y w)) = ((L:ℝ)+1)*W.H N := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      W.H_draw] using N.draw.vector_ent (fun _ : Fin (L+1) => W.see N.val)
  have marg (i : Fin (L+1)) : ofVar ν (fun w => Y w i) = N :=
    (of_eq.mpr (N.draw.same_marginal i N.val)).trans (realize_of N)
  have ht (i : Fin (L+1)) :
      (μ.prod ν).ent (W.see (plus (fun w => X w i) (fun w => Y w i))) ≤
      W.H N + 3*W.increment N := by
    rw [← W.H_of,← add_of,marg]
    linarith [charges i]
  have hs := ((μ.prod ν).vector_le (fun i =>
    W.see (plus (fun w => X w i) (fun w => Y w i)))).trans
      (sum_le_sum (s := univ) (fun i _ => ht i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  have hd : ν.ent (fun w => W.code (Y w)) = W.H (N.noise_sum (L+1)) :=
    W.digit_entropy _ _
  rw [entY,hd] at h
  change (μ.prod ν).ent (fun w => W.vector (plus X Y w)) ≤ _ at hs
  linarith [W.sum_bound hn L noiseCap]

end QIso.Entropy.Window
