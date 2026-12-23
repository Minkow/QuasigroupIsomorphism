import Quasigroup.RefuteRead

/-! Preserving the unread suffix through arbitrary successful parses shows that the entire language of accepted refutations is prefix-free. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)

def Leaves (p : Parser α) := ∀ v w, p v = some w → ∀ r, p (v++r) = some (w++r)

omit [DecidableEq α] in
theorem chain {a : α → Parser α} (c : ∀ i, Leaves (a i)) (l : List α) : Leaves (all a l) := by
  induction l with
  | nil =>
    intro v w h r
    have e : v = w := Option.some.inj h
    rw [e]
    rfl
  | cons i t h =>
    intro v w e r
    rw [all] at e ⊢
    cases m : a i v with
    | none => rw [m] at e; contradiction
    | some u =>
      rw [m] at e
      rw [c i _ _ m r]
      exact h u w e r

variable {next : Partial α → Parser α} (stable : ∀ t, Leaves (next t))
include stable in
theorem placed (h : x ∉ s.keys) (y : α) : Leaves (enter s next h y) := by
  unfold enter
  split
  · exact stable _
  intro v w e r
  rw [Option.some.inj e]

include stable in
theorem action (i : Token α) : Leaves (command d P Q s next i) := by
  cases i with
  | clash =>
    intro v w h r
    simp only [command] at h ⊢
    split at h
    next => contradiction
    next e => rw [if_neg e,Option.some.inj h]
  | force u v =>
    rw [command]
    split
    · split
      · exact placed _ stable _ _
      exact fun _ _ => nofun
    exact fun _ _ => nofun
  | split i =>
    rw [command]
    split
    · exact chain (placed _ stable _) _
    exact fun _ _ => nofun

theorem suffix (k : ℕ) : Leaves (read d P Q k s) := by
  induction k generalizing s with
  | zero => exact fun _ _ => nofun
  | succ k ih =>
    rintro (_|⟨i,v⟩) w h r
    · contradiction
    exact action d P Q s ih i v w h r

end QIso.Refute

