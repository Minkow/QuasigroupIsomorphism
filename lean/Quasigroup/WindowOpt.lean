import Quasigroup.WindowGain

/-! Compactness and comparison on a short support. The simplex uses
formal words but the objective uses only observed entropy. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G Ω Δ A : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype Δ]
  (W : Window G)

def push (p : G → ℝ) (v : G) := ∑ x, p x * (if v = W.view x then (1:ℝ) else 0)

theorem push_dist (μ : Law Ω) (X : Ω → G) :
    W.push (μ.dist X) = μ.dist (W.see X) := by
  funext v
  exact (μ.avg_dist X (fun x => if v = W.view x then 1 else 0)).symm

theorem push_H (P : Prob G) : shannon (W.push P.p) = W.H P := by
  rw [← realize_of P]
  change shannon (W.push (P.draw.dist P.val)) = _
  rw [push_dist,← distribution_entropy,H_of]

theorem continuous_H : Continuous (fun p : G → ℝ => shannon (W.push p)) := by
  refine (continuous_shannon G).comp ?_
  apply continuous_pi
  intro v
  unfold push
  fun_prop

def energy (p q : G → ℝ) :=
  shannon (conv (fun a b => W.view (a-b)) p q) -
    (shannon (W.push p) + shannon (W.push q))/2

theorem continuous_energy :
    Continuous (fun w : (G → ℝ) × (G → ℝ) => W.energy w.1 w.2) := by
  exact ((continuous_shannon G).comp (continuous_conv (fun x y => W.view (x-y)))).sub
    (((W.continuous_H.comp continuous_fst).add
      (W.continuous_H.comp continuous_snd)).div_const _)

theorem energy_eq (P Q : Prob G) : W.energy P.p Q.p = W.distance P Q := by
  rw [energy,push_H,push_H,Window.distance]
  congr 1
  rw [← realize_of P,← realize_of Q]
  change shannon (conv _ (P.draw.dist _) (Q.draw.dist _)) = _
  rw [← Law.dist_map₂,← distribution_entropy,Prob.add_neg,H_of]
  rfl

def objective (N : Prob G) (β : ℝ) (w : (G → ℝ) × (G → ℝ)) :=
  W.energy w.1 w.2 + β * (W.energy w.1 N.p + W.energy w.2 N.p)

theorem continuous_objective (N : Prob G) (β : ℝ) : Continuous (W.objective N β) := by
  have hc : Continuous (fun _ : G → ℝ => N.p) := continuous_const
  have hpair : Continuous (fun p : G → ℝ => (p,N.p)) := continuous_id.prodMk hc
  have hr : Continuous (fun p : G → ℝ => W.energy p N.p) := by
    have e := W.continuous_energy.comp hpair
    exact e
  have hf : Continuous (fun w : (G → ℝ) × (G → ℝ) => W.energy w.1 N.p) := hr.comp continuous_fst
  have hs : Continuous (fun w : (G → ℝ) × (G → ℝ) => W.energy w.2 N.p) := hr.comp continuous_snd
  have hb : Continuous (fun _ : (G → ℝ) × (G → ℝ) => β) := continuous_const
  exact W.continuous_energy.add (hb.mul (hf.add hs))

def fromFace (N P : Prob G) := P.p ∈ face (Set.range N.val)

def orient (s : Bool) (P : Prob G) := if s then P.reflect else P

def bill (P Q N : Prob G) (s : Bool) (β : ℝ) :=
  W.gap P Q + β*(W.distance (orient s P) N + W.distance (orient (!s) Q) N)

theorem bill_swap (P Q N : Prob G) (β : ℝ) :
    W.bill P Q N true β = W.bill Q P N false β := by
  simp only [bill,Window.gap,Bool.not_true,Bool.not_false]
  rw [add_comm P Q,add_comm (W.H P),add_comm (W.distance _ _)]

structure Optimal (P Q N : Prob G) (β : ℝ) : Prop where
  left : fromFace N P
  right : fromFace N Q.reflect
  least : ∀ U V, fromFace N U → fromFace N V.reflect →
    W.bill P Q N false β ≤ W.bill U V N false β

variable {N P Q : Prob G} {β : ℝ} {r : ℕ}

omit [AddCommGroup G] in
theorem fromFace.refl (N : Prob G) : fromFace N N := by
  have f := N.draw.feasible (fun x => Set.mem_range_self (f := N.val) x)
  change (ofVar N.draw N.val).p ∈ _ at f
  rwa [realize_of] at f

theorem face_short (h : fromFace N P) (hn : W.Short N r) : W.Short P r := by
  intro x
  obtain ⟨i,hi⟩ := occupied_mem h x
  change W.size x.val ≤ r
  exact hi ▸ hn i

theorem to_bill (h : fromFace N Q.reflect) (hn : W.Short N r) (hr : r ≤ W.radius)
    (P : Prob G) (β : ℝ) :
    W.objective N β (P.p,Q.reflect.p) = W.bill P Q N false β := by
  have hh := W.reflect_H (W.face_short h hn) hr
  rw [reflect_twice] at hh
  simp only [objective,energy_eq,bill,orient,Bool.not_false,if_false,if_true,
    Bool.false_eq_true,Window.gap,Window.distance,reflect_twice]
  rw [hh]

theorem optimal_exists (hn : W.Short N r) (hr : r ≤ W.radius) (β : ℝ) :
    ∃ P Q, W.Optimal P Q N β := by
  have k := compact_face (Set.range N.val)
  have e := fromFace.refl N
  obtain ⟨w,hw,hmin⟩ := (k.prod k).exists_isMinOn ⟨(N.p,N.p),e,e⟩
    (W.continuous_objective N β).continuousOn
  let P : Prob G := ⟨w.1,hw.1.1⟩
  let Q : Prob G := (⟨w.2,hw.2.1⟩ : Prob G).reflect
  have eq : Q.reflect = ⟨w.2,hw.2.1⟩ := reflect_twice _
  have hq : fromFace N Q.reflect := by rw [eq]; exact hw.2
  refine ⟨P,Q,hw.1,hq,?_⟩
  intro U V hu hv
  rw [← W.to_bill hq hn hr,← W.to_bill hv hn hr,eq]
  exact hmin (show (U.p,V.reflect.p) ∈ _ from ⟨hu,hv⟩)

theorem first (o : W.Optimal P Q N β) (hn : W.Short N r) (hr : r ≤ W.radius) (hb : 0 ≤ β) :
    W.gap P Q + β * W.distance P N ≤ (1+2*β)*W.distance N N := by
  have h := o.least N N.reflect (fromFace.refl _) (by rw [reflect_twice]; exact fromFace.refl _)
  have hq := W.dist_nonneg (W.face_short o.right hn) hn hr hr
  have e : W.gap N N.reflect = W.distance N N := by
    rw [Window.gap,Window.distance,W.reflect_H hn hr]
  simp only [bill,orient,Bool.not_false,Bool.false_eq_true,if_false,if_true,
    e,reflect_twice] at h
  linarith [mul_nonneg hb hq]

omit [AddCommGroup G] in
theorem conditioned_face {μ : Law Ω} {X : Ω → G} (h : fromFace N (ofVar μ X))
    (Z : Ω → A) (a : Ω) :
    fromFace N (ofVar (μ.given Z a) (fun w => X w.val)) := by
  apply Law.feasible
  intro w
  by_contra hu
  exact (μ.dist_pos X w.val).ne' (h.2 _ hu)

theorem exchange (o : W.Optimal P Q N β) {μ : Law Ω} {ν : Law Δ} {X : Ω → G} {Y : Δ → G}
    {B : Type*} (s : Bool) (hx : ofVar μ X = if s then Q else P)
    (hy : ofVar ν Y = if s then P else Q)
    (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) :
    W.bill (ofVar μ X) (ofVar ν Y) N s β ≤
      W.bill (ofVar (μ.given Z a) (fun w => X w.val))
        (ofVar (ν.given T b) (fun w => Y w.val)) N s β := by
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at hx hy
  · rw [hx,hy]
    apply o.least
    · exact conditioned_face (hx.symm ▸ o.left) Z a
    · rw [reflect_of]
      exact conditioned_face (N := N) (μ := ν) (X := -Y) (by rw [← reflect_of,hy]; exact o.right) T b
  · rw [bill_swap,bill_swap,hx,hy]
    apply o.least
    · exact conditioned_face (hy.symm ▸ o.left) T b
    · rw [reflect_of]
      exact conditioned_face (N := N) (μ := μ) (X := -X) (by rw [← reflect_of,hx]; exact o.right) Z a

end QIso.Entropy.Window
