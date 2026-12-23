import Quasigroup.RefuteRead

/-! Soundness for arbitrary, possibly adversarial instruction streams and any recursion limit. Follow a genuine isomorphism through every forced value and through its branch of a split. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)
variable {cont : Partial α → Parser α} {w r : Code α}

def Safe (p : Partial α → Parser α) :=
  ∀ t f, t.allows P Q f → ∀ a b, p t a ≠ some b

theorem safe_enter (h : Safe P Q cont) (fresh : x ∉ s.keys)
    (v : s.allows P Q f) (a b : Code α) :
    enter s cont fresh (f x) a ≠ some b := by
  rw [enter,dif_pos (s.free fresh v.2)]
  exact h _ f ((s.add_iff P Q _ _ f).mpr ⟨v,rfl⟩) _ _

theorem safe_command (h : Safe P Q cont) (v : s.allows P Q f)
    (a : Token α) : command d P Q s cont a w ≠ some r := by
  cases a with
  | clash =>
    simp only [command,if_pos (s.required P Q v)]
    exact nofun
  | force i j =>
    rw [command]
    split
    next u =>
      split
      next fresh =>
        rw [← s.forced P Q v u.1 u.2]
        exact safe_enter P Q s h fresh v _ _
      exact nofun
    exact nofun
  | split i =>
    rw [command]
    split
    next fresh =>
      intro e
      obtain ⟨a,b,j⟩ := every e _ (d.full (f i))
      exact safe_enter P Q s h fresh v a b j
    exact nofun

theorem safe (k : ℕ) : Safe P Q (read d P Q k) := by
  induction k with
  | zero => intro t g u a b; exact nofun
  | succ k ih =>
    intro t g u a b
    cases a with
    | nil => exact nofun
    | cons i l => exact safe_command d P Q t ih u i

theorem sound (h : checked d P Q k w = true) : ¬∃ g, P.Iso Q g := by
  rintro ⟨g,v⟩
  exact safe d P Q (k+1) (Partial.empty α) g
    ⟨v,fun _ i => (notMem_empty _ i).elim⟩ _ _ ((checked_iff _ _ _ _ _).mp h)

end QIso.Refute

