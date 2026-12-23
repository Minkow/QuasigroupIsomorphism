import Quasigroup.AgendaScale

/-! An integer upper bound for each fork, including choices that are rejected immediately. -/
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
open Geometry.Stage
variable {b : Setup α n z s} {k : ℕ}

structure Paid (s : Stack.Scale) (C D : Config P) (k : ℕ) : Prop where
  slots : 0 < k
  step : Step s C D (Real.logb 2 k)

theorem Step.discount (h : Step s C D f) (positive : 0 < k)
    (le : Real.logb 2 k ≤ f) : Paid s C D k :=
  ⟨positive,logCount_nonneg _,h.nested,h.move.mono le⟩

theorem Step.unit (h : Step s C D 0) : Paid s C D 1 := h.discount one_pos (by simp)

def Page.tuples (p : Page H) (t : ℕ) := Fintype.card (H.scope p.mark).Orbits ^ t

theorem Page.tuple_pos (p : Page H) (t : ℕ) : 0 < p.tuples t :=
  pow_pos (Fintype.card_pos_iff.mpr ⟨(H.scope p.mark).root⟩) _

theorem Step.tuple (h : Step s C D (p.price k)) : Paid s C D (p.tuples k) :=
  h.discount (p.tuple_pos _) (logCount_pow _ _).le

theorem Paid.joint (b : Setup α n z s) (h : (pos H (p::L)).Proper s)
    {A : Finset (H.scope p.mark).Orbits}
    (g : Real.logb 2 n / (2*z) ≤ (H.scope p.mark).gain A) :
    Paid s (pos H (p::L)) (enlarged H (p::L) (p.lift A)) (tickets n z) := by
  refine ⟨b.slots,.extend h b.upper _ (H.within _ _) (logCount_nonneg _)
    (.joint ?_ b.ticket_bound)⟩
  rwa [b.d_eq,b.z_eq,Page.lift,(H.includeScope p.mark).gain]

def pairCount (n z : ℕ) (H : Stage P) (A B : Finset H.Orbits) :=
  pairSlots n z (H.short (A ∪ B)).length

theorem Paid.pair (b : Setup α n z s) (h : (pos H (p::L)).Proper s)
    {A B : Finset H.Orbits}
    (within : H.spanned (A ∪ B) ⊆ p.region) (e : H.Pair (z^6) A B) :
    Paid s (pos H (p::L)) (enlarged H (p::L) (A ∪ B)) (pairCount n z H A B) := by
  refine ⟨b.pairs _,.extend h b.upper _ within (logCount_nonneg _)
    (.pair ?_ (b.pair_bound (H.short_gain _)))⟩
  rw [b.z_eq,← Nat.cast_pow]
  exact e.growth

end QIso.Agenda

