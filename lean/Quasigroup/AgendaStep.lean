import Quasigroup.AgendaRefresh
import Quasigroup.StackDiscount

/-! Local correctness on source states. A step is certified once, then used for any target branch of no greater fan-out. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}

namespace Nested
theorem tail (h : Nested H (p::L)) : Nested H L := by cases h; assumption
theorem head (h : Nested H (p::L)) : p.Good := by cases h; assumption
theorem fits (h : Nested H (p::L)) : p.region ⊆ ceiling H L := by cases h; assumption
end Nested

def pos (H : Stage P) (L : List (Page H)) : Config P := ⟨H,L⟩

theorem Config.Proper.fit (h : (pos H (p::L)).Proper s) :
    Stack.Fits s H.level (L.map Page.render) p.render := h.valid.head

theorem Config.Proper.waiting (h : (pos H (p::L)).Proper s)
    (test : 2*(H.level-p.entry) < p.radius) : p.mark.Nonempty :=
  p.waiting h.nested.head test h.fit.positive

theorem Config.Proper.fee (h : (pos H (p::L)).Proper s) :
    Real.logb 2 (Fintype.card (H.scope p.mark).Orbits) ≤ p.radius :=
  p.price_bound h.nested.head h.fit.started

theorem Config.Proper.cap (h : (pos H (p::L)).Proper s) : p.radius ≤ s.d :=
  h.fit.size.trans h.valid.tail.top_bounds.2

structure Step (s : Stack.Scale) (C D : Config P) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  nested : Nested D.stage D.pages
  move : Stack.Move s C.stage.level C.frames D.stage.level D.frames f

namespace Step

theorem proper (u : Step s C D f) (h : C.Proper s) : D.Proper s :=
  let v := u.move.progress h.valid h.bounded
  ⟨u.nested,v.1,v.2.2.1⟩

theorem pay (u : Step s C D f) (h : C.Proper s) :
    (D.state (u.proper h)).budget + f + 1 ≤ (C.state h).budget :=
  (u.move.progress h.valid h.bounded).2.2.2

theorem legal (u : Step s C D f) (h : C.Proper s) {k : ℕ} (few : Real.logb 2 k ≤ f) :
    Stack.Local s k (some (C.state h)) (some (D.state (u.proper h))) :=
  .progress _ _ (u.move.mono few)

theorem extend (h : (pos H L).Proper s) (all : Real.logb 2 (Fintype.card α) ≤ s.d)
    (A : Finset H.Orbits) (within : H.spanned A ⊆ ceiling H L)
    (ge : 0 ≤ f) (cost : Stack.Fee s (H.gain A) f) :
    Step s (pos H L) (enlarged H L A) f :=
  ⟨ge,(h.nested.renewed (included H A) within).1,
    .increase ((logCount_mono (card_le_univ _)).trans all)
      (refresh_frames (included H A) L) cost⟩

end Step

end QIso.Agenda

