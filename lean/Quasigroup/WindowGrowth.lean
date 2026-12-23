import Quasigroup.WindowRestrict

/-!
# A complete local enlargement step

The conclusions concern the observed group, not the sampled formal
span. The short representatives selected at this step can even be
chosen additive in formal coordinates. This property is used before
shortening them.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
universe u
variable {Ω : Type*} {G : Type u} [AddCommGroup G] [Fintype G] {W : Window G}
  [Fintype Ω] (μ : Law Ω) {X : Ω → G} {p t : ℕ}

theorem range_of (W : Window G) (X : Ω → G) :
    Set.range (W.see (ofVar μ X).val) = Set.range (W.see X) := by
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    have h : ∃ i, j.val = X i := by
      by_contra! h
      exact j.property.ne' (μ.dist_zero h)
    obtain ⟨i,e⟩ := h
    exact ⟨i,congrArg W.view e.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨X i,μ.dist_pos X i⟩,rfl⟩

theorem distance_self (W : Window G) (X : Ω → G) :
    W.distance (ofVar μ X) (ofVar μ X) =
      (μ.prod μ).ent (W.see (minus X X)) - μ.ent (W.see X) := by
  rw [Window.distance,Prob.add_neg,H_of,H_of]
  ring

variable [Fact p.Prime]

theorem grow (hP : ∀ x : G, p • x = 0) (hx : W.Fits X 1)
    (L : ℕ) (hLp : 0 < L) (hL : p ≤ 2^L) (ht : 0 < t)
    (cap : 12*(t+1)*L ≤ W.radius) {K B n : ℝ}
    (hK : 0 ≤ K) (supp : logValues (W.see X) ≤ μ.ent (W.see X) + K)
    (dbl : (μ.prod μ).ent (W.see (minus X X)) - μ.ent (W.see X) ≤ 2*K)
    (hb : 1 ≤ penaltySize t)
    (spread : 8*(1+K+4*(penaltySize t+2)*K) ≤
      μ.ent (W.see X) + K - (t:ℝ)*Real.logb 2 p)
    (budget : 12*(penaltySize t+2+7*L)*K ≤ B) (hB : 0 < B)
    (hn : 1 ≤ n) (hn' : (t:ℝ)*Real.logb 2 p ≤ n) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V) (S : W.Space V (t*2)),
      (∀ a b, S.rep (a+b) = S.rep a + S.rep b) ∧ S.rep 0 = 0 ∧
      S.Generated X ∧
      (t:ℝ)*Real.logb 2 p/2 - 4*B ≤ logOrder V ∧
      S.loss μ X ≤ 1026*((L:ℝ)+Real.logb 2 (n+2))*S.delta μ X := by
  have hsup : logValues (W.see (ofVar μ X).val) ≤ W.H (ofVar μ X) + K := by
    rw [H_of,logValues,W.range_of μ]
    exact supp
  have d : W.distance (ofVar μ X) (ofVar μ X) ≤ 2*K := by
    rwa [W.distance_self μ X]
  obtain ⟨D,hD,lo,hi,hcost⟩ := one_sample hP ((W.fits_of μ X 1).mpr hx)
    L hLp hL ht cap hK hsup d hb (by rw [H_of]; exact spread) budget hB
  letI := Fintype.ofFinite hD.Directions
  have dir : Real.logb 2 (Fintype.card hD.Directions) ≤ n := by
    rw [← Nat.card_eq_fintype_card,← hD.observed_size]
    exact hi.trans hn'
  have len : 12*(t+1) ≤ W.radius := (Nat.le_mul_of_pos_right _ hLp).trans cap
  let U := hD.actual hP
  let C := U.chart hx (by omega) (by omega)
  obtain ⟨A,hA⟩ := C.minimizer μ
  obtain ⟨gen,idx,contr⟩ := C.contract μ (hD.exponent hP) L hLp hL n hn dir A hA
  refine ⟨A,inferInstance,inferInstance,U.restrict A,?_,hD.lift_zero hP,?_,?_,?_⟩
  · exact fun a b => hD.lift_add hP a.val b.val
  · exact U.generated A hx (by omega) (by omega) gen
  · rw [hD.cost_identity hP μ hx (by omega)] at hcost
    change C.loss μ ⊤ ≤ 2*B at hcost
    unfold width at lo
    rw [hD.observed_size] at lo
    rw [bits,AddSubgroup.card_top,bits] at idx
    unfold logOrder
    linarith
  · unfold C at contr
    rw [U.loss_identity A μ hx _ _,U.delta_identity A μ hx _ _] at contr
    exact contr

end QIso.Entropy.Window
