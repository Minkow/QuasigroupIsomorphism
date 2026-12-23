import Quasigroup.Sifting

/-! A successful sift certifies membership even before the table
has been completed. A failure stays inside the ambient subgroup
and fixes all previously settled points. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

theorem in_group (le : groupOf T ≤ H) (m : g ∈ H) (e : sift U T g = some r) : r ∈ H := by
  induction U generalizing T g with
  | nil => contradiction
  | cons x U ih =>
    rw [sift] at e
    cases h : lookup x T g with
    | none =>
      rw [h] at e
      exact Option.some.inj e ▸ m
    | some t =>
      rw [h] at e
      exact ih ((below_group le).trans inf_le_left)
        (H.mul_mem (H.inv_mem (le (entry (found h).1))) m) e

theorem fixes_old (e : sift U (below x T) g = some r) (fixed : g • x = x) :
    r • x = x :=
  in_group (H := stabilizes x) ((below_group (T := T) le_rfl).trans inf_le_right) fixed e

theorem residual (le : groupOf T ≤ H) (m : g ∈ H) (h : lookup x T g = some r) :
    r⁻¹*g ∈ H ⊓ stabilizes x :=
  ⟨H.mul_mem (H.inv_mem (le (entry (found h).1))) m,(found h).2⟩

theorem sound (base : Base H U) (le : groupOf T ≤ H) (m : g ∈ H)
    (e : sift U T g = none) : g ∈ groupOf T := by
  induction U generalizing T g H with
  | nil =>
    rw [base _ m (by simp)]
    exact Subgroup.one_mem _
  | cons x U ih =>
    rw [sift] at e
    cases h : lookup x T g with
    | none => simp [h] at e
    | some t =>
      rw [h] at e
      have k := ih base.drop (below_group le) (residual le m h) e
      have a : groupOf (below x T) ≤ groupOf T :=
        (below_group le_rfl).trans inf_le_left
      simpa only [mul_inv_cancel_left] using (groupOf T).mul_mem (entry (found h).1) (a k)

theorem split (base : Base H (x::U)) (le : groupOf T ≤ H) (m : g ∈ H)
    (e : sift (x::U) T g = none) :
    ∃ t ∈ (1:G)::T, t⁻¹*g ∈ groupOf (below x T) := by
  rw [sift] at e
  cases h : lookup x T g with
  | none => simp [h] at e
  | some t =>
    rw [h] at e
    exact ⟨t,(found h).1,sound base.drop (below_group le) (residual le m h) e⟩

end QIso.Sims
