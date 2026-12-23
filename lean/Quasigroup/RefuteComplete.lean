import Quasigroup.RefuteExtend
import Quasigroup.RefuteSound

/-! The producer returns an accepted stream exactly on negative instances. Existence of any accepted stream has the same meaning. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)
variable [Fintype α]

omit [Fintype α] in
theorem clash (u : ¬s.consistent P Q) (l : ℕ) (w : Code α) :
    read d P Q (l+1) s (.clash :: w) = some w := by
  simp only [read,command,if_neg u]

theorem consumed (k : ℕ) (room : Fintype.card α ≤ s.keys.card+k) (u : Impossible P Q s) :
    Consumed d P Q s k := by
  induction k generalizing s with
  | zero =>
    have b := card_le_univ s.keys
    have t := eq_univ_of_card s.keys (by omega)
    have v := conflict P Q s u (fun i => t.symm ▸ mem_univ i)
    exact fun w => clash d P Q s v 0 w
  | succ k ih =>
    intro w
    rw [write,writeStep]
    split
    next v =>
      exact instruction d P Q s (k := k) (fun t h => ih t (by omega)) u v _ _
    next v => exact clash d P Q s v (k+1) w

theorem generated :
    checked d P Q (Fintype.card α) (stream d P Q (Fintype.card α)) = true ↔
      ¬∃ g, P.Iso Q g := by
  refine ⟨sound d P Q,fun u => (checked_iff _ _ _ _ _).mpr ?_⟩
  have v := consumed d P Q (Partial.empty α) (Fintype.card α) (by omega)
    ((empty P Q).mpr u) []
  rw [List.append_nil] at v
  exact v

theorem certifiable :
    (∃ w, checked d P Q (Fintype.card α) w = true) ↔ ¬∃ g, P.Iso Q g :=
  ⟨fun ⟨_,u⟩ => sound d P Q u,fun v => ⟨_,(generated d P Q).mpr v⟩⟩

end QIso.Refute

