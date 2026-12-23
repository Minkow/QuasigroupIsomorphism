import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The greatest minimizer and the enlargement algorithm (§6)

The feasible inputs need not form a lattice. The sum of two short
spaces can have twice the allowed representative length. We require a
shortening operation at low score instead of assuming feasible sums.
A bounded trial can likewise replace an intersection by a cheaper
feasible extension.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso
universe u v

structure Region (X : Type u) [PartialOrder X] where
  feasible : Finset X
  score : X → ℝ
  size : X → ℕ
  strict : StrictMono size
  meet : X → X → X
  join : X → X → X
  threshold : ℝ
  good : ∃ x ∈ feasible, score x ≤ threshold
  inter : ∀ x ∈ feasible, ∀ y ∈ feasible, meet x y ∈ feasible
  left : ∀ x ∈ feasible, ∀ y ∈ feasible, x ≤ join x y
  right : ∀ x ∈ feasible, ∀ y ∈ feasible, y ≤ join x y
  submod : ∀ x ∈ feasible, ∀ y ∈ feasible,
    score (meet x y) + score (join x y) ≤ score x + score y
  shorten : ∀ x ∈ feasible, ∀ y ∈ feasible, score (join x y) ≤ threshold →
    ∃ z ∈ feasible, score z ≤ score (join x y) ∧
      (score z = score (join x y) → z = join x y)

namespace Region
variable {X : Type u} [PartialOrder X] (R : Region X) {a u w : X}

def Best (x : X) : Prop :=
  x ∈ R.feasible ∧ ∀ y ∈ R.feasible, R.score x ≤ R.score y

def Greatest (x : X) : Prop := R.Best x ∧ ∀ y, R.Best y → y ≤ x

theorem Best.low {R : Region X} (ha : R.Best a) : R.score a ≤ R.threshold := by
  obtain ⟨x, hx, h⟩ := R.good
  exact (ha.2 x hx).trans h

theorem recover_join (ha : R.Best a) {x y : X} (hx : x ∈ R.feasible)
    (hy : y ∈ R.feasible) (h : R.score (R.join x y) ≤ R.score a) :
    R.Best (R.join x y) := by
  obtain ⟨z, hz, le, uniq⟩ := R.shorten x hx y hy (h.trans ha.low)
  have e := uniq (le_antisymm le (h.trans (ha.2 z hz)))
  exact ⟨e ▸ hz, fun t ht => h.trans (ha.2 t ht)⟩

theorem closed (ha : R.Best a) (hw : R.Best w) :
    R.Best (R.meet a w) ∧ R.Best (R.join a w) := by
  have hm := R.inter a ha.1 w hw.1
  have h := R.submod a ha.1 w hw.1
  have hj := R.recover_join ha ha.1 hw.1 (by linarith [hw.2 _ hm])
  exact ⟨⟨hm, fun t ht => by linarith [hw.2 _ hj.1, ha.2 t ht]⟩, hj⟩

theorem unique : ∃! x, R.Greatest x := by
  obtain ⟨g, hg, _⟩ := R.good
  obtain ⟨m, hm, hmin⟩ := exists_min_image R.feasible R.score ⟨g, hg⟩
  let S := R.feasible.filter R.Best
  have ne : S.Nonempty := ⟨m, mem_filter.mpr ⟨hm, hm, hmin⟩⟩
  obtain ⟨a, ha, largest⟩ := exists_max_image S R.size ne
  have opt : R.Best a := (mem_filter.mp ha).2
  have h : R.Greatest a := by
    refine ⟨opt, fun y hy => ?_⟩
    have hj := (R.closed opt hy).2
    have le := largest _ (mem_filter.mpr ⟨hj.1, hj⟩)
    have e : a = R.join a y := by
      refine (R.left a opt.1 y hy.1).eq_or_lt.resolve_right ?_
      exact fun lt => (not_lt_of_ge le) (R.strict lt)
    exact (R.right a opt.1 y hy.1).trans e.ge
  exact ⟨a, h, fun y hy => le_antisymm (h.2 y hy.1) (hy.2 a h.1)⟩

/-- The strict inequality is essential when the trial rule breaks ties
by larger size. -/
theorem escape (ha : R.Greatest a) (hw : w ∈ R.feasible) (h : ¬w ≤ a) :
    R.score a < R.score (R.join w a) ∧ R.score (R.meet w a) < R.score w := by
  have ht : R.score a < R.score (R.join w a) := by
    by_contra! he
    have hj := R.recover_join ha.1 hw ha.1.1 he
    exact h ((R.left w hw a ha.1.1).trans (ha.2 _ hj))
  exact ⟨ht, by linarith only [ht, R.submod w hw a ha.1.1]⟩

/-- Optimize over the smaller family of trials at one step. -/
def Chosen (T : Finset X) (w : X) : Prop :=
  w ∈ T ∧ (∀ x ∈ T, R.score w ≤ R.score x) ∧
    ∀ x ∈ T, R.score x = R.score w → R.size x ≤ R.size w

theorem choose_trial (T : Finset X) (hne : T.Nonempty) : ∃ w, R.Chosen T w := by
  obtain ⟨t, ht, least⟩ := exists_min_image T R.score hne
  let candidates := T.filter fun x => R.score x = R.score t
  have hn : candidates.Nonempty := ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩
  obtain ⟨w, hw, win⟩ := exists_max_image candidates R.size hn
  obtain ⟨hw', he⟩ := mem_filter.mp hw
  exact ⟨w, hw', fun x hx => he.trans_le (least x hx),
    fun x hx eq => win x (mem_filter.mpr ⟨hx, eq.trans he⟩)⟩

theorem stay (ha : R.Greatest a) {T : Finset X} (hw : R.Chosen T w)
    (ok : T ⊆ R.feasible)
    (replace : ∀ t ∈ T, ∃ y ∈ T, R.score y ≤ R.score (R.meet t a)) :
    w ≤ a := by
  by_contra h
  obtain ⟨y, hy, le⟩ := replace w hw.1
  exact (not_lt_of_ge ((hw.2.1 y hy).trans le)) (R.escape ha (ok hw.1) h).2

/-- Conditions needed of the bounded enumeration routine. No claim is
made that the intersection itself is in the family of trials. -/
structure Trials (a : X) where
  options : X → Finset X
  step : X → X
  pick : ∀ x ∈ R.feasible, x ≤ a → R.Chosen (options x) (step x)
  ok : ∀ x ∈ R.feasible, x ≤ a → options x ⊆ R.feasible
  extends_base : ∀ x ∈ R.feasible, x ≤ a → ∀ y ∈ options x, x ≤ y
  replace : ∀ x ∈ R.feasible, x ≤ a → ∀ t ∈ options x,
    ∃ y ∈ options x, R.score y ≤ R.score (R.meet t a)
  progress : ∀ x ∈ R.feasible, x < a → ∃ y ∈ options x, x < y ∧ R.score y ≤ R.score x

namespace Trials
variable {R : Region X} (T : R.Trials a)

theorem step_ok (ha : R.Greatest a) (hu : u ∈ R.feasible) (le : u ≤ a) :
    T.step u ∈ R.feasible ∧ u ≤ T.step u ∧ T.step u ≤ a := by
  have chosen := T.pick u hu le
  exact ⟨T.ok u hu le chosen.1, T.extends_base u hu le _ chosen.1,
    R.stay ha chosen (T.ok u hu le) (T.replace u hu le)⟩

theorem fixed_iff (ha : R.Greatest a) (hu : u ∈ R.feasible) (le : u ≤ a) :
    T.step u = u ↔ u = a := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y, hy, lt, lower⟩ := T.progress u hu (lt_of_le_of_ne le hn)
    have pick := T.pick u hu le
    rw [h] at pick
    have tie := le_antisymm lower (pick.2.1 y hy)
    exact (not_lt_of_ge (pick.2.2 y hy tie)) (R.strict lt)
  · rintro rfl
    obtain ⟨_, h1, h2⟩ := T.step_ok ha hu le
    exact le_antisymm h2 h1

/-- A uniform bound on the number of strict moves, even when a local
choice is noncanonical. -/
theorem reaches (ha : R.Greatest a) (hu : u ∈ R.feasible) (le : u ≤ a)
    (fuel : ℕ) (bound : R.size a ≤ R.size u + fuel) : T.step^[fuel] u = a := by
  induction fuel generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact le.eq_or_lt.resolve_right (fun h => by have := R.strict h; omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨ok, inc, stays⟩ := T.step_ok ha hu le
    apply ih ok stays
    rcases inc.eq_or_lt with eq | lt
    · have e := (T.fixed_iff ha hu le).mp eq.symm
      rw [← eq, e]
      omega
    · have := R.strict lt
      omega
end Trials

theorem equivariant {Y : Type v} [PartialOrder Y] (S : Region Y)
    (e : X ≃o Y) (domain : ∀ x, x ∈ R.feasible ↔ e x ∈ S.feasible)
    (cost : ∀ x, R.score x = S.score (e x)) (ha : R.Greatest a) : S.Greatest (e a) := by
  have h : ∀ x, R.Best x ↔ S.Best (e x) := by
    intro x
    constructor
    · intro hx
      refine ⟨(domain x).mp hx.1, fun y hy => ?_⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [← cost, ← cost]
      exact hx.2 z ((domain _).mpr hy)
    · intro hx
      refine ⟨(domain x).mpr hx.1, fun y hy => ?_⟩
      rw [cost, cost]
      exact hx.2 _ ((domain _).mp hy)
  refine ⟨(h a).mp ha.1, fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  exact e.monotone (ha.2 _ ((h z).mpr hy))

end Region
end QIso
