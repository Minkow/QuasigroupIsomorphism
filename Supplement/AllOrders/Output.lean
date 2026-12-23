import Supplement.Trace.Certificate
import Supplement.Colors.Goal

/-!
# A shared output type above and below the size threshold

A reader is checked against the state of the actual search. Correctness
therefore gives a condition on the input directly, even if different
presentations of the same coset are used at the two sizes.
-/
set_option autoImplicit false
namespace QIso.Supplement.AllOrders
open Equiv Short Schreier Glue
variable {A : Type} {N l : ℕ} {b : ℝ}

structure Output (A : Type) where
  state : State (Perm A)
  count : ℕ
  data : Trace.Bits
  reader : Trace.Reader

structure Correct (u : Output A) (F : Goal (Perm A)) (l : ℕ) (b : ℝ) : Prop where
  exact_state : F.Matches u.state
  short : ∀ a L, u.state = some (a,L) → L.length ≤ l
  record : Trace.Certificate u.reader u.data (u.state = none) b
  paid : (u.count : ℝ) ≤ b

namespace Correct
variable {u : Output A} {F : Goal (Perm A)} (h : Correct u F l b)
include h

theorem negative : u.state = none ↔ ¬ ∃ g, F.accepts g :=
  Colors.rejects h.exact_state

theorem check (e : A ≃ Fin N) (g : Perm A) :
    Sims.Cache.accepts e u.state g = true ↔ F.accepts g :=
  (Sims.Cache.accepts_iff e u.state g).trans (Schreier.finish h.exact_state g).symm

theorem coset_output {a : Perm A} {L : List (Perm A)} (o : u.state = some (a,L)) :
    F.accepts a ∧ groupOf L = F.source ∧
    (∀ g, F.accepts g ↔ g ∈ coset a (groupOf L)) ∧ L.length ≤ l := by
  have ok := h.exact_state
  rw [o] at ok
  exact ⟨ok.1,ok.2,Schreier.finish ok,h.short a L o⟩

theorem reader (s : Trace.Bits) :
    Trace.verify u.reader s = true ↔ s = u.data ∧ ¬ ∃ g, F.accepts g :=
  (h.record.accept s).trans (and_congr Iff.rfl h.negative)

theorem certificate : (∃ s, Trace.verify u.reader s = true) ↔ ¬ ∃ g, F.accepts g :=
  h.record.complete.trans h.negative

theorem enlarge {d : ℝ} (le : b ≤ d) : Correct u F l d :=
  ⟨h.exact_state,h.short,⟨h.record.reads,h.record.length.trans le⟩,h.paid.trans le⟩

end Correct
end QIso.Supplement.AllOrders
