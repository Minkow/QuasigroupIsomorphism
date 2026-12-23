import Quasigroup.FollowRespond
import Quasigroup.FollowPack

/-! At a completed source stage the stored answer is already the answer for the branch. No global solution set is inspected here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

structure Terminal (P Q : Table α) where
  finish : ∀ {C : Config P}, C.Clear → View C Q → Option (Answer α)
  exact : ∀ {C : Config P} (h : C.Clear) (V : View C Q), Represents V.live (finish h V)
  short : ∀ {C : Config P} (h : C.Clear) (V : View C Q), Tiny (finish h V)

def reference (P Q : Table α) : Terminal P Q where
  finish _ V := V.sheet.data.out
  exact h V g := (V.exact g).trans ((V.sheet.done h.2 g).trans
    (V.sheet.data.full (fun x => h.2.symm ▸ mem_univ x) g))
  short _ V := V.sheet.data.short

end QIso.Follow

