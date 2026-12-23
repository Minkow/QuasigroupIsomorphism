import Quasigroup.Components
import Quasigroup.Support
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Bounding a whole nonabelian kernel by the current batch budgets

Choose a legal root assignment per connected component. The product
decomposition is proved in Components. A change in just one component
moves exactly the batches meeting it, even when loops have shrunk the
available choices. The estimate is therefore point-weighted.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Consistency.Network

variable {I α : Type*} {C : I → Type*} {R : Pairs C} (N : Network R)
  [∀ i, Finite (C i)]

def active (q : N.Part) : Prop := ∃ s t : Solution R, s.val q.out ≠ t.val q.out

def charge (q : N.Part) : ℝ := Real.logb 2 (Nat.card (N.Options q))

omit [∀ i, Finite (C i)] in
theorem no_charge (q : N.Part) (s : Solution R) (h : ¬ N.active q) : N.charge q = 0 := by
  have hh : ∀ a b : N.Options q, a = b := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
    exact Subtype.ext (by_contra fun he => h ⟨u,v,he⟩)
  haveI : Subsingleton (N.Options q) := ⟨hh⟩
  haveI := N.options_nonempty s q
  simp [charge]

theorem option_pos (s : Solution R) (q : N.Part) :
    (0:ℝ) < Nat.card (N.Options q) := by
  haveI := N.options_nonempty s q
  exact Nat.cast_pos.mpr Nat.card_pos

theorem charge_nonneg (s : Solution R) (q : N.Part) : 0 ≤ N.charge q := by
  haveI := N.options_nonempty s q
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α := N.Options q)))

theorem log_split [Fintype N.Part] (s : Solution R) :
    Real.logb 2 (Nat.card (Solution R)) = ∑ q, N.charge q := by
  rw [N.factor_count,Nat.cast_prod,Real.logb_prod _ _ (fun q _ => (N.option_pos s q).ne')]
  rfl

def visible (F : Finset I) := F.image N.part
def agreeOn (F : Finset I) (s t : Solution R) := ∀ i ∈ F, s.val i = t.val i

theorem log_observe (s : Solution R) (F : Finset I) :
    ∑ q ∈ N.visible F, N.charge q ≤ ∑ i ∈ F, Real.logb 2 (Nat.card (C i)) := by
  let see (u : Solution R) (i : F) := u.val i.val
  have h := N.observed_count s (N.visible F) see (by
    intro u v he q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact N.agree u v (N.out (N.part i)).symm (congrFun he ⟨i,hi⟩))
  rw [Nat.card_pi,← Finset.prod_subtype F (fun _ => Iff.rfl)
    (fun i => Nat.card (C i))] at h
  have h₁ (i : I) : 0 < (Nat.card (C i):ℝ) := by
    haveI : Nonempty (C i) := ⟨s.val i⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_prod,Nat.cast_prod] at hc
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (prod_pos fun q _ => N.option_pos s q) hc
  rw [Real.logb_prod _ _ (fun q _ => (N.option_pos s q).ne'),
    Real.logb_prod _ _ (fun i _ => (h₁ i).ne')] at he
  exact he

variable [Fintype α] [DecidableEq α] (P : Table α) (F : α → Finset I)

/-- Agreement on y and on x*y forces agreement on x. The point may
lie in a fixed subtable, in which case its position list is empty. -/
def Forced (P : Table α) (F : α → Finset I) (R : Pairs C) :=
  ∀ (s t : Solution R) x y, agreeOn (F y) s t → agreeOn (F (P.mul x y)) s t →
    agreeOn (F x) s t

def support (F : α → Finset I) (q : N.Part) : Finset α :=
  if N.active q then univ.filter (fun x => q ∈ N.visible (F x)) else univ

omit [∀ i, Finite (C i)] [DecidableEq α] in
theorem moves (h : Forced P F R) (cover : ∀ i, ∃ x, i ∈ F x) (q : N.Part) :
    ∃ x, ∀ y ∉ N.support F q, P.mul x y ∈ N.support F q := by
  obtain ⟨x,hx⟩ := cover q.out
  refine ⟨x,?_⟩
  by_cases a : N.active q
  · rw [support,if_pos a]
    obtain ⟨s,t,ne⟩ := a
    obtain ⟨u,hu⟩ := N.separate q s t ne
    have hs (z : α) (hz : q ∉ N.visible (F z)) : agreeOn (F z) t u := by
      intro i hi
      exact by_contra fun e => hz (mem_image.mpr ⟨i,hi,(hu i).mp e⟩)
    intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy ⊢
    by_contra hxy
    exact ((hu q.out).mpr (N.out q)) (h t u x y (hs y hy) (hs _ hxy) q.out hx)
  · simp [support,a]

theorem support_budget [Fintype N.Part] (s : Solution R) (x : α) :
    (∑ q, if x ∈ N.support F q then N.charge q else 0) ≤
      ∑ i ∈ F x, Real.logb 2 (Nat.card (C i)) := by
  apply le_trans _ (N.log_observe s (F x))
  conv_rhs => rw [← univ_inter (N.visible _), ← filter_mem_eq_inter,sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  by_cases h : N.active q
  · simp [support,h]
  · simp [N.no_charge q s h]

theorem total_charge [Fintype N.Part] (s : Solution R)
    (h : Forced P F R) (cover : ∀ i, ∃ x, i ∈ F x) :
    (Fintype.card α:ℝ) * Real.logb 2 (Nat.card (Solution R)) ≤
      2 * ∑ x, ∑ i ∈ F x, Real.logb 2 (Nat.card (C i)) := by
  rw [N.log_split s]
  exact (P.support_sum (N.support F) N.charge (N.charge_nonneg s)
    (N.moves P F h cover)).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun x _ => N.support_budget F s x) (by norm_num))

end QIso.Consistency.Network
