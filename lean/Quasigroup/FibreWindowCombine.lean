import Quasigroup.FibreWindowReturn
import Quasigroup.FibreMeterAll

/-! Failure of the graph projection is a sound rejection. On success, solve only the fibre in the retained module. The returned charge includes the failed search as well. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws Module
variable [DecidableEq I] [DecidableEq J] (d : ℕ) (w : Space L.D)

variable [Finite G] [FiniteDimensional (ZMod p) (Space L.D)]
    {U} (D : Comparison U) (P : Lift π)
    {l : FibreLink.Limits} {r : FibreMeter.Rate} (A : FibreAction.Board G) (ha : A.Based)
    (z : FibreMeter.Evaluation (grid U S d 0 D.target).covers l r) {F : ℝ} (hz : FibreMeter.price l r ≤ F)

def combine (ha : A.Based) (hz : FibreMeter.price l r ≤ F)
    (use : ∀ s : Stage U S d D.target, FibreGrid.Reply s.fibre F) :
    FibreGrid.Reply {b | ∃ g, π g = b ∧ ∀ j, D.allowed g j} (F+F) := by
  have pay := z.paid.trans hz
  have ok := z.correct
  cases e : z.state with
  | none =>
    rw [e] at ok
    have miss : ¬∃ g, U.compares S g 0 D.target d := by
      rintro ⟨g,h⟩
      exact (ok _).mp ((coverage U S d _ _ g).mpr h)
    refine ⟨⟨none,Reply.rejected.mpr ?_,?_⟩,z.spent,le_trans pay
      (le_add_of_nonneg_right (le_trans (by positivity) pay))⟩
    · rintro ⟨_,g,_,h⟩
      exact D.reject S d miss ⟨g,h⟩
    exact (show 1 ≤ Nat.card G from Nat.card_pos)
  | some p =>
    obtain ⟨u,T⟩ := p
    rw [e] at ok
    let s := stage U S d D.target P u T ok
    let y := use s
    refine ⟨s.restore D A rfl ha y.toSmall,z.spent+y.spent,?_⟩
    rw [Nat.cast_add]
    exact add_le_add pay y.paid

end QIso.FibreWindow

