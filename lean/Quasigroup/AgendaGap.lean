import Quasigroup.AgendaAbsorb

/-! The new mark can be disjoint from the old one. Containment of generated tables suffices for replacement and descent. -/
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

def revise (p : Page H) (L : List (Page H)) (B : Finset H.Orbits) : Config P :=
  if 3*p.radius ≤ 4*H.gain B then pos H (p.replace B :: L)
  else pos H (Page.fresh H B :: p :: L)

theorem Page.replaced {B : Finset H.Orbits} (h : p.Good)
    (started : p.entry ≤ H.level) (clean : H.root ∉ B)
    (within : H.spanned B ⊆ p.region) (test : 3*p.radius ≤ 4*H.gain B) :
    (p.replace B).Good := by
  refine ⟨clean,?_,?_⟩
  · change 3*p.radius ≤ 4*(Real.logb 2 (H.spanned B).card-p.entry)
    unfold Stage.level at started
    unfold Stage.gain at test
    linarith
  exact (sub_le_sub (logCount_mono (card_le_card within)) (le_refl p.entry)).trans h.high

theorem Step.revise (h : (pos H (p::L)).Proper s)
    {B : Finset H.Orbits} (within : H.spanned B ⊆ p.region)
    (clean : H.root ∉ B) (t : ℕ)
    (low : (t+1:ℝ)*(8*s.z) ≤ Real.logb 2 B.card)
    (high : Real.logb 2 B.card ≤ Real.logb 2 p.mark.card - (t+1:ℝ)*(8*s.z)) :
    Step s (pos H (p::L)) (Agenda.revise p L B) (p.price t) := by
  have fee : p.price t ≤ t*p.radius := mul_le_mul_of_nonneg_left h.fee (Nat.cast_nonneg _)
  unfold Agenda.revise
  split
  next yes =>
    have r := Page.replaced h.nested.head h.fit.started clean within yes
    exact ⟨p.price_nonneg t,.cons h.nested.tail r (within.trans h.nested.fits),
      .change t (Nat.cast_nonneg _) rfl rfl (logCount_nonneg _) high fee⟩
  next no =>
    exact ⟨p.price_nonneg t,.cons h.nested (Page.launch clean) within,
      .down t (Nat.cast_nonneg _) rfl (le_of_not_ge no)
        (logCount_nonneg _) low (H.mark_log _) fee⟩

theorem Step.gap (h : (pos H (p::L)).Proper s)
    {T : Finset (H.scope p.mark).Orbits}
    (clean : (H.scope p.mark).root ∉ T) (t : ℕ)
    (low : (t+1:ℝ)*(8*s.z) ≤ Real.logb 2 T.card)
    (high : Real.logb 2 T.card ≤ Real.logb 2 p.mark.card - (t+1:ℝ)*(8*s.z)) :
    Step s (pos H (p::L)) (Agenda.revise p L (p.lift T)) (p.price t) := by
  apply Step.revise (B := p.lift T) h (H.within _ _) (p.lift_clean clean) t
  · rwa [p.lift_card]
  rwa [p.lift_card]

end QIso.Agenda

