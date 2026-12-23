import Quasigroup.RecordTheorem

/-! The comparison procedure is called only with a pivot in the source list and a member of the target list. One may replace its behavior on all other pairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBook
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}

variable [MulAction G X] [DecidableEq X] (A B : List X) (p q : Procedures G X)
    (e : p.colors = q.colors) (r : G) (S : List G) (L k : ℕ)
    (same : ∀ r S x, x ∈ A → ∀ y, y ∈ B → p.compare r S x y = q.compare r S x y)

include e in
theorem last : endRun p A B L r S = endRun q A B L r S := by
  rw [endRun,endRun,terminal,terminal,e]

include e same in
theorem uses_lists : search p A B L k r S = search q A B L k r S := by
  induction k generalizing r S with
  | zero => exact last A B p q e r S L
  | succ k ih =>
    rw [search,search]
    cases z : pivot S L A with
    | none => exact last A B p q e r S L
    | some x =>
      apply congrArg collect
      apply List.map_congr_left
      intro y h
      have t := same r S _ (selected A L S z).1 y h
      simp only [t]
      rw [show search p A B L k = search q A B L k from funext fun u => funext (ih u)]

include e same in
theorem ext : Records.solve p A B L r S k = Records.solve q A B L r S k := by
  rw [Records.solve,Records.solve,uses_lists A B p q e r S L k same]
end QIso.BatchBook

