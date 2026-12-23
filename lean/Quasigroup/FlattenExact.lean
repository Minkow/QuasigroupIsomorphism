import Quasigroup.FlattenPacket

/-! The single simultaneous system is equivalent to transport of the entire syntax tree. No validity, regularity or agreement of the evaluated colors is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}
open Condition
open Shared (datum Data projector)

theorem exact (A : Formula Z s) (D : Formula Z t) (e : Move s t) :
    Meets e.act (list A D) ↔ A.push e = D := by
  induction A generalizing t with
  | constant x =>
    cases e
    cases D with
    | constant y => simp [list,meet_guard,Formula.push]
  | @branch B s n K g A ih =>
    cases e with
    | @cons B C s t a e =>
      let E := Move.cons a e
      cases D with
      | @branch C t m L h D =>
        by_cases j : n = m
        · subst m
          rw [list,dif_pos rfl,meet_append,key_exact,meet_all,at_branch]
          refine and_congr_right (fun _ => forall_congr' fun i => ?_)
          exact branch_exact E _ _ _ _ _ (fun v => ih i (D i) v)
        rw [list,dif_neg j,meet_one]
        exact iff_of_false id (different E K g A L h D j)

theorem compare_all {F : Cell s → Z} {A : Formula Z s}
    {y : Cell t → Z} {L : List (Formula Z t)}
    (covers : ∀ e : Move s t, A.push e ∈ L ↔ ∀ x, y (e.act x) = F x) (e : Move s t) :
    (∃ D ∈ L, Meets e.act (list A D)) ↔ ∀ x, y (e.act x) = F x := by
  rw [← covers]
  simp only [exact]
  exact ⟨fun ⟨_,h,w⟩ => w.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

end QIso.Flatten

