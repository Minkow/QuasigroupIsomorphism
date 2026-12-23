import Quasigroup.SiftBuild

/-! Filtering a completed table by a prefix gives generators of
the pointwise stabilizer in the original subgroup. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def trim : List X → List G → List G
  | [], T => T
  | x::U, T => trim U (below x T)

theorem trim_le (U : List X) (T : List G) : (trim U T).Sublist T := by
  induction U generalizing T with
  | nil => exact List.Sublist.refl _
  | cons x U ih => exact (ih _).trans (List.filter_sublist)

theorem lower (base : Base H (x::U)) (le : groupOf T ≤ H) (cl : Closed (x::U) T) :
    groupOf (below x T) = groupOf T ⊓ stabilizes x := by
  refine le_antisymm (below_group le_rfl) (fun g m => ?_)
  have e := complete base le cl g m.1
  rw [fixed (show g • x = x from m.2)] at e
  exact sound base.drop (below_group le) ⟨le m.1,m.2⟩ e

variable {V : List X}

theorem trim_group (base : Base H (U ++ V)) (le : groupOf T ≤ H) (cl : Closed (U ++ V) T) (g : G) :
    g ∈ groupOf (trim U T) ↔ g ∈ groupOf T ∧ ∀ x ∈ U, g • x = x := by
  induction U generalizing H T with
  | nil => simp [trim]
  | cons x U ih =>
    rw [List.cons_append] at base cl
    rw [trim,ih base.drop (below_group le) cl.drop,lower base le cl]
    change (_ ∧ g • x = x) ∧ _ ↔ _
    rw [and_assoc,List.forall_mem_cons]
    rfl

theorem stabilizer [Finite X] {b : ℕ} (size : Nat.card X ≤ b)
    (base : Base (⊤ : Subgroup G) (U ++ V)) (S : List G) (g : G) :
    g ∈ groupOf (trim U (table (U ++ V) b S)) ↔ g ∈ groupOf S ∧ ∀ x ∈ U, g • x = x := by
  obtain ⟨e,h⟩ := built size base S
  rw [trim_group base le_top h,e]

end QIso.Sims
