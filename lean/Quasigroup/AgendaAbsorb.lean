import Quasigroup.AgendaRoot

/-! A small mark can be re-examined immediately after a single absorption. Rapid growth is tested only inside the current region. -/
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

def Page.lift (p : Page H) (T : Finset (H.scope p.mark).Orbits) :=
  T.image (H.includeScope p.mark).name

def Page.price (p : Page H) (t : ℕ) :=
  (t:ℝ) * Real.logb 2 (Fintype.card (H.scope p.mark).Orbits)

theorem Page.price_nonneg (p : Page H) (t : ℕ) : 0 ≤ p.price t :=
  mul_nonneg (Nat.cast_nonneg _) (logCount_nonneg _)

theorem Page.lift_card (p : Page H) (T : Finset (H.scope p.mark).Orbits) :
    (p.lift T).card = T.card :=
  card_image_of_injective _ (H.includeScope p.mark).name_injective

theorem Page.lift_clean (p : Page H) {T : Finset (H.scope p.mark).Orbits}
    (clean : (H.scope p.mark).root ∉ T) : H.root ∉ p.lift T := by
  intro m
  obtain ⟨i,hi,w⟩ := mem_image.mp m
  exact clean ((H.includeScope p.mark).name_injective
    (w.trans (H.includeScope p.mark).root.symm) ▸ hi)

theorem Step.single (h : (pos H (p::L)).Proper s)
    (all : Real.logb 2 (Fintype.card α) ≤ s.d)
    (small : Real.logb 2 p.mark.card ≤ s.d / s.z) {i : H.Orbits} (hi : i ∈ p.mark) :
    Step s (pos H (p::L)) (enlarged H (p::L) {i}) (Real.logb 2 p.mark.card) := by
  have a : ({i} : Finset H.Orbits) ⊆ p.mark := singleton_subset_iff.mpr hi
  exact .extend h all _ (H.expansion_le _ a) (logCount_nonneg _)
    (.small (H.outside _ (fun t => h.nested.head.clean (a t)) (singleton_nonempty _)) small)

theorem Step.rapid (h : (pos H (p::L)).Proper s) (hz : s.z = z)
    (all : Real.logb 2 (Fintype.card α) ≤ s.d)
    {T : Finset (H.scope p.mark).Orbits} (r : (H.scope p.mark).Rapid z T) :
    Step s (pos H (p::L)) (enlarged H (p::L) (p.lift T)) (p.price T.card) := by
  refine .extend h all _ (H.within _ _) (p.price_nonneg _)
    (.rapid T.card (Nat.cast_nonneg _) ?_ ?_)
  · rw [hz,Page.lift,(H.includeScope p.mark).gain]
    exact (Stage.rapid_iff.mp r).2.2.2.le
  exact mul_le_mul_of_nonneg_left (h.fee.trans h.cap) (Nat.cast_nonneg _)

end QIso.Agenda

