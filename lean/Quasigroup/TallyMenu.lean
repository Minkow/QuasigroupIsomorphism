import Quasigroup.TallyJoint

/-! Generate a comparison record for every admissible assignment of the short name list. If either named target portion is too large, stop before enumerating assignments. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable (b : Setup α n z s) (V : View (pos H (p::L)) Q)
variable {l : List Axis.{u}} (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d)
variable (A B : Finset H.Orbits) (U Y : Finset V.stage.Orbits) (m : ℕ) (a : Ink α)

def menu : List (Item (enlarged H (p::L) (A ∪ B)) Q) :=
  if U.card ≤ 2^m ∧ Y.card ≤ 2^m then
    univ.toList.map fun t => named V (V.pairGuide A B U Y a t)
  else []

theorem menu_eq :
    (menu V A B U Y m a).map Item.value = V.menu A B U Y m a := by
  rw [menu,View.menu]
  split
  · simp only [List.map_map,Function.comp_def,erase_named]
    rfl
  rfl

include b ok room in
theorem menu_good :
    ∀ x ∈ menu V A B U Y m a, x.Good s l n z := by
  rw [menu]
  split
  · apply Batch.raw_map
    intro t
    apply named_good b V ok room
    change (List.finRange (H.short (A ∪ B)).length).length ≤ n
    rw [List.length_finRange]
    exact (Nat.lt_two_pow_self (n := (H.short (A ∪ B)).length)).le.trans (short b (A ∪ B))
  exact fun _ h => (List.not_mem_nil h).elim

end QIso.Follow.Tally

