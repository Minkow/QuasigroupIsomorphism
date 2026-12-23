import Quasigroup.FollowRespond

/-! Every retained child comes from its actual list of candidates. Discarding a list at the cap cannot introduce a new record. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

namespace Fork
variable {V : View C Q} {W : View D Q}
omit [Fintype α]

theorem cap_mem {xs : List (View D Q)}
    {safe : ∀ W ∈ xs, W.live ⊆ V.live}
    {hit : ∀ g ∈ V.live, xs.length ≤ k ∧ ∃ W ∈ xs, g ∈ W.live}
    (a : W ∈ (cap V k xs safe hit).branches) : W ∈ xs := by
  unfold cap at a
  split at a
  · exact a
  exact (List.not_mem_nil a).elim

theorem index_mem {I : Type v} {A : Finset I} {u : I → View D Q}
    {safe : ∀ i ∈ A, (u i).live ⊆ V.live}
    {hit : ∀ g ∈ V.live, A.card ≤ k ∧ ∃ i ∈ A, g ∈ (u i).live}
    (a : W ∈ (indexed V k A u safe hit).branches) : ∃ i, u i = W := by
  unfold indexed at a
  obtain ⟨i,_,t⟩ := List.mem_map.mp (cap_mem a)
  exact ⟨i,t⟩

end Fork

end QIso.Follow

