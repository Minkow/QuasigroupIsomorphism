import Quasigroup.WindowLabels

/-! Chronological accounting of the loss. Labels of both single letters
and two-letter sums are preserved when the enlarged space is repacked. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G V U Ω : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup U]
    {W : Window G} {X : Ω → G} {r b s : ℕ}

theorem logOrder_prod (V U : Type*) [Finite V] [Finite U] [Nonempty V] [Nonempty U] :
    logOrder (V × U) = logOrder V + logOrder U := by
  rw [logOrder,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

namespace Space
variable (S : W.Space V r) [Fintype Ω] (μ : Law Ω)

/-- This identity needs only the two label entropies. -/
theorem account {U : Type*} [AddCommGroup U] [Finite V] [Finite U]
    {cap : 2*b+r ≤ W.radius} {hr : 2*r ≤ W.radius}
    (T : (S.reduce cap hr).Space U s) (J : W.Space (V × U) (r+s)) (X : Ω → G)
    (h₁ : μ.ent (J.label ∘ X) = μ.ent (T.label ∘ X))
    (h₂ : (μ.prod μ).ent (J.label ∘ Law.plus X X) =
      (μ.prod μ).ent (T.label ∘ Law.plus X X)) :
    J.loss μ X = S.loss μ X + T.loss μ X ∧
    J.delta μ X = S.delta μ X + T.delta μ X := by
  have eq : (S.reduce cap hr).see X = S.label ∘ X := rfl
  have eq' : (S.reduce cap hr).see (Law.plus X X) = S.label ∘ (Law.plus X X) := rfl
  simp only [loss,delta,h₁,h₂,eq,eq',logOrder_prod]
  constructor <;> ring

theorem join_account [Finite V] [Finite U] {cap : 2*b+r ≤ W.radius} {hr : 2*r ≤ W.radius}
    (T : (S.reduce cap hr).Space U s) (hs : s ≤ b)
    (add : ∀ a c, T.rep (a+c) = T.rep a + T.rep c) (zero : T.rep 0 = 0)
    (hx : W.Fits X 1) (room : 2+s ≤ b) (large : 2*s ≤ b) (stable : 2*(r+s) ≤ W.radius) :
    let J := S.join T hs add zero
    J.loss μ X = S.loss μ X + T.loss μ X ∧
    J.delta μ X = S.delta μ X + T.delta μ X := by
  intro J
  have h (x y : G) (h₁ : W.size x ≤ 2) (h₂ : W.size y ≤ 2) :
      J.label x = J.label y ↔ T.label x = T.label y :=
    S.join_same T hs add zero h₁ h₂ room large stable
  exact S.account μ T J X (μ.change fun a c =>
    h _ _ ((hx a).trans (by decide)) ((hx c).trans (by decide)))
    ((μ.prod μ).change fun a c => h _ _ (pair_short hx a) (pair_short hx c))

theorem repack_preserves {T : W.Space V s}
    (same : ∀ v, W.view (T.rep v) = W.view (S.rep v)) (hx : W.Fits X 1)
    (hr : r ≤ W.radius) (hs : s ≤ W.radius) (room : 2 ≤ W.radius) :
    T.loss μ X = S.loss μ X ∧ T.delta μ X = S.delta μ X := by
  have h (x y : G) (h₁ : W.size x ≤ 2) (h₂ : W.size y ≤ 2) :
      T.label x = T.label y ↔ S.label x = S.label y :=
    S.repack_eq same hr hs (h₁.trans room) (h₂.trans room)
  have h₁ : μ.ent (T.label ∘ X) = μ.ent (S.label ∘ X) :=
    μ.change fun a c => h _ _ ((hx a).trans (by decide)) ((hx c).trans (by decide))
  have h₂ : (μ.prod μ).ent (T.label ∘ Law.plus X X) =
      (μ.prod μ).ent (S.label ∘ Law.plus X X) :=
    (μ.prod μ).change fun a c => h _ _ (pair_short hx a) (pair_short hx c)
  simp only [loss,delta,h₁,h₂,and_self]

theorem delta_le (hx : W.Fits X 1) (cap : 2*b+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (hb : 2 ≤ b) :
    S.delta μ X ≤ (μ.prod μ).ent (W.see (Law.plus X X)) - μ.ent (W.see X) := by
  let Q := S.reduce cap hr
  have h := Q.noise_cond μ μ (X := X) (Y := X) (r := 1) (s := 1) hx hx
    (show 1 ≤ b by omega) (show 1 ≤ b by omega)
  have e := h.symm.le.trans ((μ.prod μ).cond_bounds _ _).2
  exact sub_le_self _ (sub_nonneg.mpr e)

variable [Nonempty Ω]

def Invariant (X : Ω → G) (c : ℝ) : Prop :=
  S.Generated X ∧ S.loss (Law.uniform Ω) X ≤ c * S.delta (Law.uniform Ω) X

theorem loss_cap (h : Letters W X) (cap : 2*b+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (hb : 2 ≤ b) {K c : ℝ}
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K)
    (hc : 0 ≤ c) (inv : S.Invariant X c) :
    S.loss (Law.uniform Ω) X ≤ c*K :=
  inv.2.trans (mul_le_mul_of_nonneg_left
    ((S.delta_le _ h.short cap hr hb).trans (initial_gap h hg)) hc)

theorem advance [Finite V] [Finite U] {cap : 2*b+r ≤ W.radius} {hr : 2*r ≤ W.radius}
    (T : (S.reduce cap hr).Space U s) (hs : s ≤ b)
    (add : ∀ a c, T.rep (a+c) = T.rep a + T.rep c) (zero : T.rep 0 = 0)
    (h : Letters W X) (room : 2+s ≤ b) (large : 2*s ≤ b) (stable : 2*(r+s) ≤ W.radius)
    {K c : ℝ} (hc : 0 ≤ c)
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K)
    (inv : S.Invariant X c) (ext : T.Invariant X c) (short : 4*(c*K)+2 ≤ (r:ℝ)) :
    ∃ J : W.Space (V × U) r, J.Invariant X c := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite U
  let J := S.join T hs add zero
  obtain ⟨h₁,h₂⟩ := S.join_account (Law.uniform Ω) T hs add zero h.short room large stable
  have k : J.Invariant X c := by
    refine ⟨S.join_generated T hs add zero h.short inv.1 ext.1 (by omega),?_⟩
    change J.loss (Law.uniform Ω) X = _ at h₁
    change J.delta (Law.uniform Ω) X = _ at h₂
    rw [h₁,h₂,mul_add]
    exact add_le_add inv.2 ext.2
  have hl := J.loss_cap h (b := 2) (by omega) stable le_rfl hg hc k
  obtain ⟨A,eq,gen⟩ := J.repack h k.1 (by omega) stable (s := r) (by omega) (by linarith)
  obtain ⟨a,d⟩ := J.repack_preserves (Law.uniform Ω) eq h.short (by omega) (by omega) (by omega)
  exact ⟨A,gen,by rw [a,d]; exact k.2⟩

end Space
end QIso.Entropy.Window
