import Quasigroup.CatalogSearch

/-! Report one output per successful assignment. Membership of each required result is independent of all failures and of the order in which the candidates are read. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
variable {X : Type a} {P : Program J A B X} {Q : Trials.{s} (A → B)} {f : Ω → X} {j : J}

def run (P : Program J A B X) (j : J) (Q : Trials.{s} (A → B)) : List X :=
  Q.items.filterMap (P.read j)

theorem run_count : (run P j Q).length ≤ Q.count := by
  rw [← Q.items_length]
  exact List.length_filterMap_le _ _

theorem run_ok (v : Sound D eval k P f)
    (u : Runs (D j) n Q (fun e a => Agrees P.pool a (eval e))) {e : Ω} (m : D j e) :
    f e ∈ run P j Q := by
  obtain ⟨i,b⟩ := u.2 e m
  exact List.mem_filterMap.mpr ⟨_,Q.present i,v.2 _ _ _ m b⟩

end QIso.Catalog

