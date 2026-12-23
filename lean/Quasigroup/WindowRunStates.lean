import Quasigroup.WindowRunResult

/-! Every intermediate state lies inside the maximal optimum and is represented in the short dictionary. This gives both an entropy bound and an elementary bound on the live list. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m

variable [Fintype G] (Q : W.Selection X r)
include Q

theorem states {A : Set G} (ha : W.Canonical X r A) (i : ℕ) :
    W.length r ↑(T.run i) ∧ (↑(T.run i) : Set G) ⊆ A := by
  induction i with
  | zero =>
    change W.length r ↑T.start ∧ (↑T.start : Set G) ⊆ A
    constructor
    · rw [m.start]
      exact (W.trivialSpace r).feasible
    rw [Input.start,m.origin,m.read,coe_singleton]
    exact Set.singleton_subset_iff.mpr ha.1.1.zero
  | succ i ih =>
    have e := m.inside Q ha ih.1 ih.2
    rw [Input.run,Function.iterate_succ_apply']
    exact ⟨e.1,e.2.2⟩

theorem live (i : ℕ) :
    W.length r ↑(T.run i) ∧ (T.run i).card ≤ T.dictionary.length ∧
      orderBits (↑(T.run i) : Set G) ≤ Real.logb 2 (Fintype.card Ω) + 5*(r:ℝ)/32 := by
  obtain ⟨A,ha,_⟩ := Q.unique
  obtain ⟨h,sub⟩ := m.states Q ha i
  refine ⟨h,?_,(h.order_le ha.1.1 sub).trans (Q.order_cap ha.1)⟩
  have f : (↑(T.run i) : Set G) ⊆ ↑T.short := by
    rw [m.short]
    exact fun _ hx => h.short hx
  refine (card_le_card (show T.run i ⊆ T.short from f)).trans ?_
  rw [Input.short]
  simpa only [List.length_map] using (T.dictionary.map T.view).toFinset_card_le

theorem state_size (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32)
    (i : ℕ) :
    Real.logb 2 (((Fintype.card Ω*Fintype.card Ω)^r * ((T.run i).card*p^r):ℕ):ℝ) ≤
      3*(r:ℝ)*(Real.logb 2 (Fintype.card Ω)+r) := by
  obtain ⟨hc,_,cap⟩ := m.live Q i
  have hp := NeZero.pos p
  have e : Real.logb 2 p ≤ (L:ℝ) := by
    have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < (p:ℝ)) (show (p:ℝ) ≤ 2^L by exact_mod_cast hL)
    rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at b
  have hr := Q.large
  have pos := hc.order_pos
  unfold orderBits at cap
  rw [Set.ncard_coe_finset] at pos cap
  exact entries_log _ _ _ _ Fintype.card_pos pos hp (by omega)
    (by linarith [Nat.cast_nonneg (α := ℝ) r]) cap

end Models

end QIso.WindowRun

