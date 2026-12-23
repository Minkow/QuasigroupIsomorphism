import Quasigroup.WindowInvariant

/-! Finite descent. A step gains at least one bit of order and restores
the original length bound. All numerical hypotheses are discharged
separately, without treating any table parameter as constant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
universe u
variable {G : Type u} {Ω : Type*} [AddCommGroup G] {W : Window G}
    {p r : ℕ} {K : ℝ} {X : Ω → G}

structure Schedule (p : ℕ) (r : ℕ) (K : ℝ) where
  L : ℕ
  t : ℕ
  B : ℝ
  n : ℝ
  c : ℝ
  stop : ℝ
  hK : 0 ≤ K
  hc : 0 ≤ c
  pos : 0 < L
  exp : p ≤ 2^L
  ht : 0 < t
  mask : 12*(t+1)*L ≤ r
  hb : 1 ≤ penaltySize t
  spread : 8*(1+K+4*(penaltySize t+2)*K) + (t:ℝ)*Real.logb 2 p ≤ stop + K
  budget : 12*(penaltySize t+2+7*L)*K ≤ B
  hB : 0 < B
  hn : 1 ≤ n
  dim : (t:ℝ)*Real.logb 2 p ≤ n
  increase : 1 ≤ (t:ℝ)*Real.logb 2 p/2 - 4*B
  contract : 1026*((L:ℝ)+Real.logb 2 (n+2)) ≤ c
  pack : 4*(c*K)+2 ≤ (r:ℝ)
  finish : stop+2*(c*K) ≤ 5*(r:ℝ)/32

def trivialSpace (W : Window G) (r : ℕ) : W.Space (⊥ : AddSubgroup G) r where
  rep _ := 0
  short _ := W.zero.le.trans (Nat.zero_le _)
  zero := rfl
  plus _ _ := by simp
  unique := fun _ _ _ => Subsingleton.elim _ _

theorem log_zero (G : Type*) [AddCommGroup G] :
    logOrder (⊥ : AddSubgroup G) = 0 := by simp [logOrder]

variable [Fintype Ω] [Nonempty Ω]

theorem seed (W : Window G) (r : ℕ) (X : Ω → G) (c : ℝ) :
    (W.trivialSpace r).Invariant X c := by
  let S := W.trivialSpace r
  have he (x y : G) : S.label x = S.label y ↔ W.view x = W.view y := by
    rw [S.label_eq]
    simp [Space.orbit,S,trivialSpace]
  let μ := Law.uniform Ω
  have h₁ : μ.ent (S.label ∘ X) = μ.ent (W.see X) := μ.change fun _ _ => he _ _
  have h₂ : (μ.prod μ).ent (S.label ∘ Law.plus X X) = (μ.prod μ).ent (W.see (Law.plus X X)) :=
    (μ.prod μ).change fun _ _ => he _ _
  refine ⟨?_,?_⟩
  · apply top_unique
    intro x _
    rw [Subsingleton.elim x (0 : (⊥ : AddSubgroup G))]
    exact AddSubgroup.zero_mem _
  · change S.loss μ X ≤ c*S.delta μ X
    rw [Space.loss,Space.delta,h₁,h₂,log_zero]
    simp

namespace Space
variable {V : Type u} [AddCommGroup V] (S : W.Space V r)

def objective (X : Ω → G) :=
  2*(Law.uniform Ω).ent (S.label ∘ X) + logOrder V - Real.logb 2 (Fintype.card Ω)

theorem final_score (h : Letters W X) (A : Schedule p r K)
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω)+K)
    (room : 3*r ≤ W.radius) (inv : S.Invariant X A.c)
    (stop : Real.logb 2 (Fintype.card Ω) - logOrder V ≤ A.stop) :
    S.objective X ≤ 5*(r:ℝ)/32 := by
  have large : 12*(A.t+1) ≤ r := (Nat.le_mul_of_pos_right _ A.pos).trans A.mask
  have hx := S.loss_cap h (b := r) (by omega) (by omega) (by omega) hg A.hc inv
  rw [loss,full_entropy _ h.distinct] at hx
  unfold objective
  linarith [A.finish]

variable [Fintype G] [Finite V] [Fact p.Prime]

theorem improve (hP : ∀ x : G, p • x = 0) (h : Letters W X) (A : Schedule p r K)
    (hd : logValues (W.see (minus X X)) ≤ Real.logb 2 (Fintype.card Ω)+K)
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω)+K)
    (room : 3*r ≤ W.radius) (inv : S.Invariant X A.c)
    (go : A.stop < Real.logb 2 (Fintype.card Ω)-logOrder V) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U) (J : W.Space U r),
      J.Invariant X A.c ∧ logOrder V + 1 ≤ logOrder U := by
  let μ := Law.uniform Ω
  have large : 12*(A.t+1) ≤ r := (Nat.le_mul_of_pos_right _ A.pos).trans A.mask
  have cap : 2*r+r ≤ W.radius := by omega
  have hr : 2*r ≤ W.radius := by omega
  let Q := S.reduce cap hr
  have low : A.stop ≤ μ.ent (Q.see X) := by
    letI := Fintype.ofFinite V
    have hl := S.loss_nonneg μ h.short (by omega) hr
    change 0 ≤ μ.ent (Q.see X) + logOrder V - μ.ent (W.see X) at hl
    have he : μ.ent (W.see X) = Real.logb 2 (Fintype.card Ω) := full_entropy _ h.distinct
    linarith
  obtain ⟨hs,dk⟩ := S.quotient_bounds h cap hr (by omega) hd hg
  obtain ⟨U,gu,fu,T,add,zero,gen,jump,pay⟩ :=
    grow (W := Q) (X := X) μ hP h.short A.L A.pos A.exp A.ht A.mask A.hK hs dk A.hb
      (by linarith [A.spread]) A.budget A.hB A.hn A.dim
  have hq : Q.Fits X 1 := h.short
  have d := T.delta_nonneg μ hq (show 2*1+A.t*2 ≤ r by omega)
    (show 2*(A.t*2) ≤ r by omega)
  have ext : T.Invariant X A.c := ⟨gen,pay.trans (mul_le_mul_of_nonneg_right A.contract d)⟩
  obtain ⟨J,hJ⟩ := S.advance T (by omega) add zero h (by omega) (by omega) (by omega)
    A.hc hg inv ext A.pack
  exact ⟨V × U,inferInstance,inferInstance,J,hJ,by rw [logOrder_prod]; linarith [A.increase]⟩

end Space

variable [Fintype G] [Fact p.Prime]

theorem good_space (hP : ∀ x : G, p • x = 0) (h : Letters W X) (A : Schedule p r K)
    (hd : logValues (W.see (minus X X)) ≤ Real.logb 2 (Fintype.card Ω)+K)
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω)+K)
    (room : 3*r ≤ W.radius) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V) (S : W.Space V r),
      S.Invariant X A.c ∧ S.objective X ≤ 5*(r:ℝ)/32 := by
  let M := Real.logb 2 (Fintype.card Ω)
  have step (k : ℕ) (V : Type u) [AddCommGroup V] [Finite V]
      (S : W.Space V r) (inv : S.Invariant X A.c)
      (le : M-logOrder V ≤ A.stop+k) :
      ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U) (J : W.Space U r),
        J.Invariant X A.c ∧ J.objective X ≤ 5*(r:ℝ)/32 := by
    induction k generalizing V with
    | zero =>
      exact ⟨V,inferInstance,inferInstance,S,inv,
        S.final_score h A hg room inv (by simpa using le)⟩
    | succ k ih =>
      rcases le_or_gt (M-logOrder V) A.stop with done | more
      · exact ⟨V,inferInstance,inferInstance,S,inv,S.final_score h A hg room inv done⟩
      obtain ⟨U,gu,fu,J,hJ,jump⟩ := S.improve hP h A hd hg room inv more
      push_cast at le
      exact ih U J hJ (by linarith)
  apply step ⌈M-A.stop⌉₊ (⊥ : AddSubgroup G) (W.trivialSpace r) (W.seed _ _ _)
  rw [log_zero]
  linarith [Nat.le_ceil (M-A.stop)]

end QIso.Entropy.Window
