import Quasigroup.StateUnion
import Quasigroup.StackOutput

/-! The number of generators before compression is at most the total input size with each successful representative counted once. -/
set_option autoImplicit false
namespace QIso.Records
open Schreier
universe u
variable {G : Type u} [Group G] {q : ℕ} {r : G} {L : List G}

theorem join_length (v : List (State G)) (h : ∀ s ∈ v, ∀ x, s = some x → x.2.length ≤ q)
    (e : join v = some (r,L)) : L.length + 1 ≤ v.length * (q+1) := by
  have s : ∀ x ∈ v.filterMap id, x.2.length ≤ q := by
    intro x u
    obtain ⟨w,i,j⟩ := List.mem_filterMap.mp u
    exact h _ i x j
  apply le_trans _ (Nat.mul_le_mul_right (q+1) (List.length_filterMap_le (f := id) (l := v)))
  unfold join at e
  cases m : v.filterMap id with
  | nil => rw [m] at e; contradiction
  | cons a t =>
    rw [m] at s e
    obtain ⟨p,M⟩ := a
    simp only [Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have b := Stack.gen_length p t q (fun y h => s y (List.mem_cons_of_mem _ h))
    have a : M.length ≤ q := s _ List.mem_cons_self
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

end QIso.Records

