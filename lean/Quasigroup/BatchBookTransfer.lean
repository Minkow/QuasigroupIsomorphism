import Quasigroup.BatchBookLocal

/-! Sufficiency of a restricted comparison specification. The auxiliary total procedure used in this proof changes no call made by the search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBook
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}

variable [MulAction G X] [DecidableEq X] (A B : List X) (p q : Procedures G X)
    (r : G) (S : List G) (k L m : ℕ)

theorem transfer (e : p.colors = q.colors) (oq : Exact q m)
    (ok : ∀ r S x, x ∈ A → ∀ y, y ∈ B →
      (reply (p.compare r S x y)).Correct (point r S x y).accepts) :
    ∃ t : Procedures G X, Exact t m ∧ Records.solve p A B L r S k = Records.solve t A B L r S k := by
  let t : Procedures G X := ⟨fun u U x y =>
    if x ∈ A ∧ y ∈ B then p.compare u U x y else q.compare u U x y,q.colors⟩
  refine ⟨t,⟨?_,oq.colors⟩,ext A B p t e r S L k ?_⟩
  · intro u U x y
    dsimp only [t]
    split
    · rename_i a
      exact ok u U x a.1 y a.2
    exact oq.compare u U x y
  intro u U x a y b
  exact (if_pos (And.intro a b)).symm
end QIso.BatchBook

