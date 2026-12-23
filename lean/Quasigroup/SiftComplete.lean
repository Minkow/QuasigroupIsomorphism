import Quasigroup.SiftClosure

/-! Induction on the base, with an inner induction on words.
After a letter is attached, the part below the first level
is absorbed by the already verified suffix of the table. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

theorem new_letter (base : Base H (x::U)) (le : groupOf T ≤ H)
    (cl : Closed (x::U) T) (full : Full U (below x T)) {a : G} (letter : a ∈ letters T)
    (m : g ∈ groupOf T) (pass : sift (x::U) T g = none) :
    sift (x::U) T (a*g) = none := by
  obtain ⟨t,mt,k⟩ := split base le (le m) pass
  have e := passed_product base le full
    (le ((groupOf T).mul_mem (letters_mem letter) (entry mt))) (cl _ letter _ mt) k
  simpa only [mul_assoc,mul_inv_cancel_left] using e

theorem complete (base : Base H U) (le : groupOf T ≤ H) (cl : Closed U T) :
    Full U T := by
  induction U generalizing H T with
  | nil => exact fun _ _ => rfl
  | cons x U ih =>
    have full := ih base.drop (below_group le) cl.drop
    intro g m
    induction m using Subgroup.closure_induction_left with
    | one => exact id_passes _ _
    | mul_left a ha _ m h =>
      exact new_letter base le cl full (List.mem_append_left _ ha) m h
    | inv_mul_cancel a ha _ m h =>
      exact new_letter base le cl full
        (List.mem_append_right _ (List.mem_map.mpr ⟨_,ha,rfl⟩)) m h

theorem member_iff (base : Base (⊤ : Subgroup G) U) (cl : Closed U T) (g : G) :
    sift U T g = none ↔ g ∈ groupOf T :=
  ⟨sound base le_top (Subgroup.mem_top _),complete base le_top cl g⟩

end QIso.Sims
