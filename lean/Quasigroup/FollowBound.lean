import Quasigroup.FollowSize
import Quasigroup.StackCompact

/-! A single theorem for large finite tables. The bounded object is the number of search nodes. The reference leaf interpretation and the geometric choice functions have no claimed bit bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack Geometry.ZScale
variable {ε : ℝ}

def root (h : Ready n z) : Fin n :=
  ⟨0,lt_of_lt_of_le (by decide) h.lowerN⟩

def referenceTree (h : Ready n (exponent n ε)) (P Q : Table (Fin n)) :=
  search P Q (root h) h (Fintype.card_fin n).le (le_refl coeff)

def answer (h : Ready n (exponent n ε)) (P Q : Table (Fin n)) :=
  compact (List.finRange n) (combine (referenceTree h P Q))

def Specification (h : Ready n (exponent n ε)) (P Q : Table (Fin n)) :=
  (target P Q).Matches (answer h P Q) ∧
  (answer h P Q = none ↔ ¬∃ g, P.Iso Q g) ∧
  ((referenceTree h P Q).empty = true ↔ ¬∃ g, P.Iso Q g) ∧
  (∀ r L, answer h P Q = some (r,L) → P.Iso Q r ∧ Short.groupOf L = P.aut ∧
    L.length ≤ (n.log2+1)*(n.log2+2)) ∧
  ((referenceTree h P Q).nodes : ℝ) ≤
    2^((6*(coeff:ℝ)+18)*(Real.logb 2 n)^((2:ℝ)-ε))

theorem checked (hp : 0 < ε) (he : ε ≤ 1/15)
    (h : Ready n (exponent n ε)) (P Q : Table (Fin n)) :
    Specification h P Q := by
  haveI : Nonempty (Fin n) := ⟨root h⟩
  obtain ⟨v,a,x⟩ := reference_result P Q (root h) h (Fintype.card_fin n).le
    (le_refl coeff) hp he
  have all (i : Fin n) : i ∈ List.finRange n := List.mem_finRange _
  have c : (target P Q).Matches (answer h P Q) := compact_correct all v
  refine ⟨c,?_,a,fun r L e => compact_answer all v
      ((Fintype.card_fin n).le.trans Nat.lt_log2_self.le) e,x⟩
  cases q : answer h P Q with
  | none =>
    rw [q] at c
    exact iff_of_true rfl c
  | some t =>
    obtain ⟨r,L⟩ := t
    rw [q] at c
    exact iff_of_false (by simp) (not_not.mpr ⟨r,c.1⟩)

theorem eventually_checked (hp : 0 < ε) (he : ε ≤ 1/15) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ h : Ready n (exponent n ε),
      ∀ P Q : Table (Fin n), Specification h P Q := by
  filter_upwards [eventually_ready hp he] with n h
  exact ⟨h,checked hp he h⟩

end QIso.Follow

