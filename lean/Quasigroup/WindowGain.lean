import Quasigroup.WindowNoise

/-! Independent noise, arbitrary scalars, and completions of a short
sum to a longer one. A completion carries its own length bound. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω Δ G : Type*} [AddCommGroup G] (W : Window G)
  {r s t : ℕ}

theorem gain [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ) {X : Ω → G} {Y : Δ → G}
    (hx : W.Fits X r) (hy : W.Fits Y s) (hr : r ≤ W.radius) (hs : s ≤ W.radius) :
    (μ.prod ν).ent (W.see (plus X Y)) - μ.ent (W.see X) =
    (μ.prod ν).info (fun w => Y w.2) (W.see (plus X Y)) := by
  rw [info_symm,info,W.noise_cond μ ν hx hy hr hs]

theorem scale_gain [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ)
    {X : Ω → G} {Y : Δ → G} (hx : W.Fits X r) (hy : W.Fits Y s)
    (cap : r+s ≤ W.radius) (n : ℕ) :
    (μ.prod ν).ent (W.see (plus (fun x => n • X x) (fun y => n • Y y))) -
        μ.ent (W.see (fun x => n • X x)) ≤
      (μ.prod ν).ent (W.see (plus X Y)) - μ.ent (W.see X) := by
  have hx' : W.Fits (fun x => n • X x) r := fun x => (W.scale _ _).trans (hx x)
  have hy' : W.Fits (fun y => n • Y y) s := fun y => (W.scale _ _).trans (hy y)
  rw [W.gain μ ν hx' hy' (by omega) (by omega),W.gain μ ν hx hy (by omega) (by omega)]
  have h : Determines (W.see (plus X Y))
      (W.see (plus (fun x => n • X x) (fun y => n • Y y))) := by
    intro a b he
    have hr (w : Ω × Δ) : W.size (plus X Y w) ≤ W.radius :=
      (W.add _ _).trans ((Nat.add_le_add (hx _) (hy _)).trans cap)
    simpa only [see,plus,Function.comp_apply,smul_add] using W.linear n _ _ (hr a) (hr b) he
  apply le_trans _ ((μ.prod ν).data_processing (fun w => Y w.2) h)
  rw [info_symm,info_symm (μ.prod ν) (fun w => Y w.2)]
  exact (μ.prod ν).data_processing _ (fun _ _ h => congrArg (n • ·) h)

variable [Fintype G] {P Q N : Prob G}

theorem short_scale (hp : W.Short P r) (n : ℕ) : W.Short (P.scale n) r := by
  change W.Short (ofVar P.draw (fun x => n • P.val x)) r
  rw [fits_of]
  exact fun i => (W.scale _ _).trans (hp i)

theorem short_mono (hp : W.Short P r) (hr : r ≤ s) : W.Short P s :=
  fun i => (hp i).trans hr

theorem noise (hp : W.Short P r) (hq : W.Short Q s) (hr : r ≤ W.radius)
    (hs : s ≤ W.radius) : W.H P ≤ W.H (P+Q) := by
  have h := W.noise_cond P.draw Q.draw hp hq hr hs
  have e := h.symm.le.trans ((P.draw.prod Q.draw).cond_bounds _ _).2
  rwa [← W.H_of,← W.H_of _ (plus _ _),← add_of,realize_of,realize_of] at e

theorem scaled_gain (hp : W.Short P r) (hq : W.Short Q s) (cap : r+s ≤ W.radius)
    (n : ℕ) :
    W.H (P.scale n+Q.scale n) - W.H (P.scale n) ≤ W.H (P+Q) - W.H P := by
  rw [← realize_of P,← realize_of Q,scale_of,scale_of,add_of,add_of,
    H_of,H_of,H_of,H_of]
  exact W.scale_gain _ _ hp hq cap n

theorem diminishing (hp : W.Short P r) (hq : W.Short Q s) (hn : W.Short N t)
    (cap : r+s+t ≤ W.radius) :
    W.H (P+Q+N) - W.H (P+Q) ≤ W.H (Q+N) - W.H Q := by
  rw [← realize_of P,← realize_of Q,← realize_of N,add_of,add_of,add_of]
  simp only [H_of]
  linarith [W.submod P.draw Q.draw N.draw hp hq hn cap]

theorem gap_nonneg (hp : W.Short P r) (hq : W.Short Q s) (hr : r ≤ W.radius)
    (hs : s ≤ W.radius) : 0 ≤ W.gap P Q := by
  have e := W.noise hq hp hs hr
  rw [add_comm] at e
  unfold Window.gap
  linarith [W.noise hp hq hr hs]

theorem abs_diff (hp : W.Short P r) (hq : W.Short Q s) (hr : r ≤ W.radius)
    (hs : s ≤ W.radius) : |W.H P - W.H Q| ≤ 2*W.distance P Q := by
  have h := W.noise (W.short_reflect hq) hp hs hr
  rw [W.reflect_H hq hs,add_comm] at h
  have k := W.noise hp (W.short_reflect hq) hr hs
  unfold Window.distance
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem dist_nonneg (hp : W.Short P r) (hq : W.Short Q s) (hr : r ≤ W.radius)
    (hs : s ≤ W.radius) : 0 ≤ W.distance P Q := by
  linarith [W.abs_diff hp hq hr hs,abs_nonneg (W.H P - W.H Q)]

theorem through [Fintype Ω] (μ : Law Ω) {X Y : Ω → G}
    (hx : W.Fits X r) (hy : W.Fits Y s) (hn : W.Short N t)
    (cap : max r s + t ≤ W.radius) :
    W.H (ofVar μ (X-Y)) + W.H N ≤
      W.H (ofVar μ X+N) + W.H (ofVar μ Y+N) := by
  rw [← realize_of N,add_of,add_of,H_of,H_of,H_of,H_of]
  exact W.triangle _ _ hx hy hn cap

def increment (N : Prob G) := W.H (N+N) - W.H N

theorem inc_nonneg (hn : W.Short N r) (cap : r ≤ W.radius) : 0 ≤ W.increment N :=
  sub_nonneg.mpr (W.noise hn hn cap cap)

theorem three (hn : W.Short N r) (cap : 3*r ≤ W.radius) :
    W.H (N+N+N) ≤ W.H N + 2*W.increment N := by
  unfold Window.increment
  linarith [W.diminishing hn hn hn (by omega)]

theorem self_le (hp : W.Short P r) (hq : W.Short Q s) (cap : r+s ≤ W.radius) :
    W.distance P P ≤ 2*W.gap P Q := by
  let μ := P.draw.prod P.draw
  let X (a : Occupied P.p × Occupied P.p) := P.val a.1
  let Y (a : Occupied P.p × Occupied P.p) := P.val a.2
  have hx : ofVar μ X = P :=
    (of_eq.mpr fun f => P.draw.left_avg P.draw (f ∘ P.val)).trans (realize_of P)
  have hy : ofVar μ Y = P :=
    (of_eq.mpr fun f => P.draw.right_avg P.draw (f ∘ P.val)).trans (realize_of P)
  have hd : ofVar μ (X-Y) = P + P.reflect := by
    simpa using (add_neg P.draw P.draw P.val P.val).symm
  have h := W.through μ (X := X) (Y := Y) (r := r) (s := r)
    (fun i => hp i.1) (fun i => hp i.2) hq (by omega)
  rw [hx,hy,hd] at h
  unfold Window.distance Window.gap
  linarith

theorem reflected (hn : W.Short N r) (cap : 2*r ≤ W.radius) :
    W.H (N+N.reflect) ≤ W.H N + 2*W.increment N := by
  have h := W.self_le hn hn (by omega)
  unfold Window.distance Window.gap at h
  unfold Window.increment
  linarith

theorem twice (hn : W.Short N r) (cap : 3*r ≤ W.radius) :
    W.H (N+N.scale 2) ≤ W.H N + 4*W.increment N := by
  let μ := N.draw
  let X := N.val
  let S : Occupied N.p × Occupied N.p → G := fun w => X w.2
  have hs : ofVar (μ.prod μ) S = N :=
    (of_eq.mpr fun f => μ.right_avg μ (f ∘ X)).trans (realize_of N)
  have h := W.through (μ.prod μ) (X := plus X X) (Y := -S) (r := r+r) (s := r)
    (fun w => (W.add _ _).trans (Nat.add_le_add (hn w.1) (hn w.2)))
    (fun w => (W.neg _).le.trans (hn w.2)) hn (by omega)
  have ht : plus X X - -S = plus X (fun i => (2:ℕ) • X i) := by
    funext w
    simp [S,plus,two_nsmul,add_assoc]
  rw [ht,← add_of,← scale_of,← add_of,← reflect_of,hs] at h
  change W.H (ofVar N.draw N.val + (ofVar N.draw N.val).scale 2) + _ ≤ _ at h
  rw [realize_of,add_comm N.reflect N] at h
  linarith [W.three hn cap,W.reflected hn (by omega)]

end QIso.Entropy.Window
