import Quasigroup.WindowProgress

/-!
# Local enlargement, from the zero table to the canonical code

The choice function sees the current code and the short equality data.
The canonical code is used only in the proof of convergence.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G : Type u} [AddCommGroup G]
  {W : Window G} {X : Ω → G} {p r : ℕ} {C D A : Set G}
  [Fintype Ω] [Nonempty Ω] [Fintype G]

def options (W : Window G) (X : Ω → G) (r : ℕ) (C : Set G) :=
  univ.filter (W.Trial X r C)

omit [Fintype Ω] [Nonempty Ω] in
theorem option_iff : D ∈ W.options X r C ↔ W.Trial X r C D := by simp [options]

namespace Selection
variable (Q : W.Selection X r)

theorem pick (C : Set G) (hc : W.length r C) :
    ∃ D, Q.region.Chosen (W.options X r C) D :=
  Q.region.choose_trial _ ⟨C,option_iff.mpr (Trial.base hc)⟩

def step (C : Set G) : Set G :=
  if h : W.length r C then (Q.pick C h).choose else C

theorem chosen (hc : W.length r C) : Q.region.Chosen (W.options X r C) (Q.step C) := by
  rw [step,dif_pos hc]
  exact (Q.pick C hc).choose_spec

variable [NeZero p] (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32) (ha : W.Canonical X r A)

def trials (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32) (ha : W.Canonical X r A) :
    Q.region.Trials A where
  options := W.options X r
  step := Q.step
  pick _ h _ := Q.chosen ((mem _ _ _).mp h)
  ok := by
    intro _ _ _ _ h
    exact (mem _ _ _).mpr (option_iff.mp h).hull.ok
  extends_base := fun _ _ _ _ h => (option_iff.mp h).hull.base
  replace := by
    intro _ _ le _ h
    obtain ⟨E,he,cheap⟩ := Q.replace_inter ha.1.1 le (option_iff.mp h)
    exact ⟨E,option_iff.mpr he,cheap⟩
  progress := by
    intro _ h lt
    obtain ⟨E,he,l,cheap⟩ := Q.progress hP L hL small ha.1 ((mem _ _ _).mp h) lt
    exact ⟨E,option_iff.mpr he,l,cheap⟩

include hP hL small ha
theorem reaches (hc : W.length r C) (le : C ⊆ A)
    (fuel : ℕ) (bound : orderBits A ≤ orderBits C + fuel) :
    Q.step^[fuel] C = A := by
  let T := Q.trials hP L hL small ha
  have h := (Q.greatest A).mpr ha
  have := Q.room
  induction fuel generalizing C with
  | zero =>
    simp only [Function.iterate_zero_apply]
    apply (show C ≤ A from le).eq_or_lt.resolve_right
    intro lt
    push_cast at bound
    linarith [hc.strict ha.1.1 lt (by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have ok : C ∈ Q.region.feasible := (mem _ _ _).mpr hc
    obtain ⟨hx,inc,stay⟩ := T.step_ok h ok le
    apply ih ((mem _ _ _).mp hx) stay
    rcases inc.eq_or_lt with eq|lt
    · have he := (T.fixed_iff h ok le).mp eq.symm
      rw [show T.step C = A from eq.symm.trans he]
      exact le_add_of_nonneg_right (by positivity)
    · have hg : 1+orderBits C ≤ orderBits (T.step C) :=
        hc.strict ((mem _ _ _).mp hx) lt (by omega)
      push_cast at bound
      linarith

end Selection

def fuel (Ω : Type*) [Fintype Ω] (r : ℕ) := ⌈Real.logb 2 (Fintype.card Ω) + 5*(r:ℝ)/32⌉₊

def Selection.result (Q : W.Selection X r) := Q.step^[fuel Ω r] (W.trivialSpace r).code

namespace Selection
variable (Q : W.Selection X r)

theorem finish [NeZero p] (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32) : W.Canonical X r Q.result := by
  obtain ⟨A,ha,_⟩ := Q.unique
  obtain ⟨V,g,f,S,rfl⟩ := ha.1.1
  have := Q.room
  have := Q.large
  have h0 : W.length r (W.trivialSpace r).code := ⟨_,_,inferInstance,_,rfl⟩
  have sub : (W.trivialSpace r).code ⊆ S.code := by
    rintro _ ⟨v,rfl⟩
    exact S.code_zero
  have low := Q.low ha.1
  rw [S.price_eq Q.letters.short (by omega) (by omega)] at low
  have e := Q.reaches hP L hL small ha h0 sub (fuel Ω r) (by
    rw [S.code_order,Space.code_order,log_zero,zero_add]
    refine le_trans ?_ (Nat.le_ceil _)
    have hu := (abs_le.mp (S.bounds Q.letters Q.neg (by omega) (by omega)).1).2
    linarith)
  rwa [result,e]

end Selection

variable [Fact p.Prime]

theorem local_search (hP : ∀ x : G, p • x = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 4*limit p (W.deficit X) ≤ W.radius) :
    W.Canonical X (limit p (W.deficit X)) (selection hP h neg room).result := by
  have hp := (Fact.out (p := p.Prime)).two_le
  exact (selection hP h neg room).finish hP _ (lg_cover hp) (parameters hp).1

end QIso.Entropy.Window
