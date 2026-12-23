import Quasigroup.FollowAdmin
import Quasigroup.FollowPairList

/-! All seven transitions have exact point-permutation semantics and an explicit target list. An empty list terminates with rejection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

def respond (bound : Fintype.card α ≤ n) (e : Event n z C D k) (V : View C Q) :
    Fork V D k := by
  cases e with
  | start H _ => exact Fork.one V.start rfl
  | pop p L _ => exact Fork.one V.pop rfl
  | single p L i hi _ => exact V.single i hi
  | rapid p L T _ => exact V.rapid T
  | gap p L F => exact V.gap F
  | pair p L W x y t => exact V.pair W x y t bound
  | joint p L W small => exact V.joint W small

theorem local_exact (bound : Fintype.card α ≤ n) (e : Event n z C D k) (V : View C Q) :
    (respond bound e V).branches.length ≤ k ∧
    ∀ g, g ∈ V.live ↔ ∃ W ∈ (respond bound e V).branches, g ∈ W.live :=
  ⟨(respond bound e V).count,(respond bound e V).union_iff⟩

theorem local_legal (b : Setup α n z s) (h : C.Proper s) (e : Event n z C D k)
    (V : View C Q) :
    let u := e.paid b h
    Stack.Local s (respond b.ambient e V).branches.length
      (some (C.state h)) (some (D.state (u.step.proper h))) :=
  (e.paid b h).step.legal h (logCount_mono (respond _ e V).count)

end QIso.Follow

