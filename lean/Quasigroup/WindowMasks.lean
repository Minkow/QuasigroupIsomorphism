import Quasigroup.WindowDouble

/-! Completion bounds and a single common charge for the masked digits. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω]
  (W : Window G) {N P Q : Prob G} {r s k m : ℕ}

def Completes (P N : Prob G) (r : ℕ) :=
  W.Short P r ∧ ∃ R, W.Short R r ∧ P+R = N

theorem copies (hp : W.Short P 1) (hq : W.Short Q 1) (le : k ≤ m) :
    W.Completes (k • P) (m • (P+Q)) (m*2) := by
  refine ⟨W.short_mono (W.short_nsmul hp k) (by omega),(m-k) • P + m • Q,
    W.short_mono (W.short_add (W.short_nsmul hp (m-k)) (W.short_nsmul hq m)) (by omega),?_⟩
  rw [← add_assoc,← add_smul,Nat.add_sub_of_le le,smul_add]

theorem mask_step (μ : Law Ω) (A B : Ω → G) (hn : W.Short N r)
    (ha : W.Completes (ofVar μ A) N r) (hb : W.Completes (ofVar μ B) N r)
    (cap : 3*r ≤ W.radius) :
    W.H (ofVar μ (A-B)+N) - W.H N ≤ 3*W.increment N := by
  obtain ⟨ha,R,hr,hR⟩ := ha
  obtain ⟨hb,S,hs,hS⟩ := hb
  let ν := N.draw
  let Y := N.val
  let B' (x : Ω × Occupied N.p) := B x.1
  have hX : W.Fits (plus A Y) (r+r) := fun w =>
    (W.add _ _).trans (Nat.add_le_add ((W.fits_of μ A _).mp ha w.1) (hn w.2))
  have hY : W.Fits B' r := fun w => (W.fits_of μ B _).mp hb w.1
  have h := W.through (μ.prod ν) hX hY hn (by omega)
  have hB : ofVar (μ.prod ν) B' = ofVar μ B := of_eq.mpr fun f => μ.left_avg ν (f ∘ B)
  have he : plus A Y - B' = plus (A-B) Y := by
    funext w
    dsimp [plus,B']
    abel
  have hw : ofVar ν Y = N := realize_of N
  rw [he,← add_of,← add_of,hB,hw] at h
  have hA := W.noise (W.short_add (W.short_add ha hn) hn) hr (by omega) (by omega)
  have hC := W.noise (W.short_add hb hn) hs (by omega) (by omega)
  rw [show ofVar μ A + N + N + R = N + N + N by
    calc
      _ = ofVar μ A + R + N + N := by rw [add_right_comm _ N R,add_right_comm _ N R]
      _ = _ := by rw [hR]] at hA
  rw [add_right_comm,hS] at hC
  linarith [W.three hn cap,show W.increment N = W.H (N+N) - W.H N by rfl]

theorem digit_gain (hn : W.Short N r) (hp : W.Short P s)
    (cap : s + 3*r ≤ W.radius) (n : ℕ) :
    W.H (P + N.scale n + N.scale (n*2)) - W.H (P + N.scale n) ≤ 4*W.increment N := by
  rw [scale_mul]
  exact (W.diminishing hp (W.short_scale hn n) (W.short_scale (W.short_scale hn 2) n)
    (by omega)).trans ((W.scaled_gain hn (W.short_scale hn 2) (by omega) n).trans
      (by linarith [W.twice hn (by omega)]))

theorem sum_short (hn : W.Short N r) (L : ℕ) : W.Short (N.noise_sum L) (L*r) := by
  induction L with
  | zero => simpa [noise_sum] using W.short_zero
  | succ L ih =>
    rw [noise_sum_succ,Nat.succ_mul]
    exact W.short_add ih (W.short_scale hn _)

theorem sum_bound (hn : W.Short N r) (L : ℕ) (cap : (L+2)*r ≤ W.radius) :
    W.H (N.noise_sum (L+1)) ≤ W.H N + 4*L*W.increment N := by
  induction L with
  | zero => simp [noise_sum]
  | succ l ih =>
    have h₁ : (l+2)*r ≤ W.radius :=
      (Nat.mul_le_mul_right r (by omega : l+2 ≤ l.succ+2)).trans cap
    have h₂ : l*r + 3*r ≤ W.radius := by rwa [← add_mul]
    have h := W.digit_gain hn (W.sum_short hn l) h₂ (2^l)
    rw [← pow_succ,← noise_sum_succ,← noise_sum_succ] at h
    push_cast
    linarith [ih h₁]

end QIso.Entropy.Window
