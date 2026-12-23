import Quasigroup.WordScan

/-! Bounding the actual sizes of intermediate tables in local search.
All estimates concern numbers of entries. They are independent of the
number of vectors in the free coefficient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
universe u
variable {Ω : Type*} {G : Type u} [AddCommGroup G]
  {W : Window G} {X : Ω → G} {r p : ℕ} {A C : Set G}
  [Fintype Ω] [Nonempty Ω] [Fintype G]

namespace Selection
variable (Q : W.Selection X r)

def state (i : ℕ) := Q.step^[i] (W.trivialSpace r).code

theorem stays [NeZero p] (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32) (ha : W.Canonical X r A) (i : ℕ) :
    W.length r (Q.state i) ∧ Q.state i ⊆ A := by
  let T := Q.trials hP L hL small ha
  have h := (Q.greatest A).mpr ha
  induction i with
  | zero =>
    refine ⟨⟨_,_,inferInstance,W.trivialSpace r,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ha.1.1.zero
  | succ i ih =>
    have he := T.step_ok h ((mem _ _ _).mpr ih.1) ih.2
    rw [state,Function.iterate_succ_apply']
    exact ⟨(mem _ _ _).mp he.1,he.2.2⟩

include Q in
omit [Fintype G] in
theorem order_cap (ha : W.Minimizes X r A) :
    orderBits A ≤ Real.logb 2 (Fintype.card Ω) + 5*(r:ℝ)/32 := by
  obtain ⟨_,_,_,S,rfl⟩ := ha.1
  have := Q.room
  have := Q.large
  have h := Q.low ha
  rw [S.price_eq Q.letters.short (by omega) (by omega)] at h
  rw [S.code_order]
  linarith [(abs_le.mp (S.bounds Q.letters Q.neg (by omega) (by omega)).1).2]

theorem state_order [NeZero p] (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32) (i : ℕ) :
    W.length r (Q.state i) ∧ orderBits (Q.state i) ≤
      Real.logb 2 (Fintype.card Ω) + 5*(r:ℝ)/32 := by
  obtain ⟨A,ha,_⟩ := Q.unique
  obtain ⟨h,sub⟩ := Q.stays hP L hL small ha i
  exact ⟨h,(h.order_le ha.1.1 sub).trans (Q.order_cap ha.1)⟩

end Selection

theorem entries_log (N m p r : ℕ) (hn : 0 < N) (hm : 0 < m) (hp : 0 < p)
    (hr : 1 ≤ r) (small : Real.logb 2 p ≤ r)
    (cap : Real.logb 2 m ≤ Real.logb 2 N + 5*(r:ℝ)/32) :
    Real.logb 2 (((N*N)^r * (m*p^r):ℕ) : ℝ) ≤
      3*(r:ℝ)*(Real.logb 2 N+r) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast hn)
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    Real.logb_mul hn'.ne' hn'.ne',Real.logb_mul hm'.ne' (by positivity),Real.logb_pow]
  nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right hr' hpos]

variable [Fact p.Prime]

/-- Before deduplication, the entire list of translated combinations
at round i has log size at most 3r(M+r). -/
theorem round_entries (hP : ∀ x : G, p • x = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 4*limit p (W.deficit X) ≤ W.radius) (i : ℕ) :
    let r := limit p (W.deficit X)
    let N := Fintype.card Ω
    let C := (selection hP h neg room).state i
    W.length r C ∧ (W.options X r C).card ≤ (N*N)^r ∧
      Real.logb 2 (((N*N)^r * (C.ncard*p^r):ℕ) : ℝ) ≤
        3*(r:ℝ)*(Real.logb 2 N+r) := by
  let Q := selection hP h neg room
  let r := limit p (W.deficit X)
  have hp := (Fact.out (p := p.Prime)).two_le
  have hl := (parameters (K := W.deficit X) hp).1
  have hr : 6 ≤ r := Q.large
  have he := (lg_interval hp).1.trans hl
  obtain ⟨hc,le⟩ := Q.state_order hP _ (lg_cover hp) hl i
  refine ⟨hc,options_card hc (by omega) _,entries_log _ _ _ _ Fintype.card_pos
    hc.order_pos (by omega) (by omega) ?_ le⟩
  exact he.trans (by linarith [Nat.cast_nonneg (α := ℝ) (limit p (W.deficit X))])

end QIso.Entropy.Window
