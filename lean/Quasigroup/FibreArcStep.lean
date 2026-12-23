import Quasigroup.Components

/-! A materialized domain filter for functional constraints. Each pass reads only the previous table. The stopping bound counts individual values across all coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Finset Relation
universe u v
variable {I : Type u} {K : I → Type v} {R : Pairs K}
set_option maxHeartbeats 1200000
variable [Fintype I] [∀ i, Fintype (K i)]
abbrev Test (K : I → Type v) := ∀ i j, K i → K j → Bool
abbrev Domain (K : I → Type v) := Finset (Σ i, K i)
def Sound (T : Test K) (R : Pairs K) := ∀ i j a b, T i j a b = true ↔ R i j a b
def Within (S : Domain K) (f : ∀ i, K i) := ∀ i, Sigma.mk i (f i) ∈ S
def Full (S : Domain K) := ∀ i, ∃ a : K i, Sigma.mk i a ∈ S
def step (T : Test K) (S : Domain K) : Domain K :=
  S.filter fun z => ∀ i, ∃ a : K i, Sigma.mk i a ∈ S ∧ T i z.1 a z.2 = true

variable (T : Test K) (S : Domain K)
theorem step_le : step T S ⊆ S := filter_subset _ _

def walk : ℕ → Domain K → Domain K
  | 0, A => A
  | r+1, A => walk r (step T A)

theorem walk_le (r : ℕ) : walk T r S ⊆ S := by
  induction r generalizing S with
  | zero => exact Subset.rfl
  | succ r ih => exact Subset.trans (ih _) (step_le T S)

theorem stationary (r : ℕ) (h : step T S = S) : walk T r S = S := by
  induction r with
  | zero => rfl
  | succ r ih => rw [walk,h,ih]

theorem halts (r : ℕ) (h : S.card ≤ r) : step T (walk T r S) = walk T r S := by
  induction r generalizing S with
  | zero =>
    apply Finset.Subset.antisymm (step_le _ _)
    rw [walk,card_eq_zero.mp (Nat.le_zero.mp h)]
    exact empty_subset _
  | succ r ih =>
    by_cases e : step T S = S
    · rw [stationary _ _ _ e,e]
    have hlt := card_lt_card (show step T S ⊂ S from
      ⟨step_le _ _,fun l => e (Finset.Subset.antisymm (step_le _ _) l)⟩)
    exact ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h))

def prune : Domain K := walk T (Fintype.card (Σ i, K i)) S
theorem sub : prune T S ⊆ S := walk_le T S _
theorem stable : step T (prune T S) = prune T S := halts T S _ (card_le_univ _)

variable {T S} (t : Sound T R)
include t
theorem keep {f : ∀ i, K i} (h : Satisfies R f) (w : Within S f) :
    Within (prune T S) f := by
  suffices ∀ r, Within (walk T r S) f from this _
  intro r
  induction r generalizing S with
  | zero => exact w
  | succ r ih =>
    apply ih
    exact fun i => mem_filter.mpr ⟨w i,fun j => ⟨_,w j,(t _ _ _ _).mpr (h j i)⟩⟩

theorem support {i : I} {a : K i} (h : Sigma.mk i a ∈ prune T S) (j : I) :
    ∃ b : K j, Sigma.mk j b ∈ prune T S ∧ R j i b a := by
  have u : Sigma.mk i a ∈ step T (prune T S) := by rwa [stable]
  obtain ⟨b,hb,e⟩ := (mem_filter.mp u).2 j
  exact ⟨_,hb,(t _ _ _ _).mp e⟩

end QIso.FibreArc

