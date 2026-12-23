import Supplement.Colors.Capacity
import Supplement.Colors.Specification
import Supplement.Colors.TaggedPrice
import Supplement.Search

/-!
# Colored quasigroups and Latin squares

For every fixed arity bound all three searches satisfy the same count
bound as in the uncolored specification. The threshold is uniform in
the family of tables. The counts do not price the representation of a
color or the time to rank the two inputs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Short Schreier Glue Follow KnownBoard Latin
universe u v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Colors
variable {n c k : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (P Q : Table (Fin n)) (room : 3*(k+1) ≤ NameBoard.width n ε)
  {I : Type u} (r : I → ℕ) {C : I → Type v}

def ordinary (f h : Tables (Fin n) r C) : State (Perm (Fin n)) × ℕ :=
  let cap := ordinary_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  (answer law w P Q x y cap, total law w P Q x y cap)

theorem ordinary_correct (b : ∀ i, r i ≤ k) (f h : Tables (Fin n) r C) :
    Specification r f h (Stack.target P Q) (Equiv.refl _)
      (ordinary law w P Q room r f h).1 (Mode.childLimit n) ∧
    ((ordinary law w P Q room r f h).2 : ℝ) ≤ Rebuilt.limit n c ε := by
  let cap := ordinary_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  exact ⟨specification _ _ _ _ _ _ _ b (exact_answer law w P Q x y cap)
    (fun _ _ t => (short law w P Q x y cap t).2.2), total_bound law w P Q x y cap⟩

variable (a : Fin n × Fin n) (m : Mode)

def latin (f h : Tables (Point (Fin n)) r C) : State (Perm (Point (Fin n))) × ℕ :=
  let cap := tagged_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  (Tagged.answer law w P Q a m x y cap, Tagged.aggregate law w P Q a m x y cap)

theorem latin_correct (b : ∀ i, r i ≤ k) (f h : Tables (Point (Fin n)) r C) :
    Specification r f h (m.goal P Q) (Mode.tagged n)
      (latin law w P Q room r a m f h).1 (Mode.finalLimit n) ∧
    ((latin law w P Q room r a m f h).2 : ℝ) ≤ Rebuilt.limit n c ε := by
  let cap := tagged_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  exact ⟨specification _ _ _ _ _ _ _ b (Tagged.exact_answer law w P Q a m x y cap)
    (fun _ _ t => (Tagged.short law w P Q a m x y cap t).2.2),
    Tagged.aggregate_bound law w P Q a m x y cap⟩

def All : Prop :=
  ∀ (I : Type u) (r : I → ℕ) (C : I → Type v), (∀ i, r i ≤ k) →
    (∀ f h : Tables (Fin n) r C,
      Specification r f h (Stack.target P Q) (Equiv.refl _)
        (ordinary law w P Q room r f h).1 (Mode.childLimit n) ∧
      ((ordinary law w P Q room r f h).2 : ℝ) ≤ Rebuilt.limit n c ε) ∧
    (∀ (a : Fin n × Fin n) (m : Mode) (f h : Tables (Point (Fin n)) r C),
      Specification r f h (m.goal P Q) (Mode.tagged n)
        (latin law w P Q room r a m f h).1 (Mode.finalLimit n) ∧
      ((latin law w P Q room r a m f h).2 : ℝ) ≤ Rebuilt.limit n c ε)

theorem all : All.{u,v} law w P Q room :=
  fun _ r _ b => ⟨ordinary_correct law w P Q room r b,
    fun a m => latin_correct law w P Q room r a m b⟩

end Colors

theorem Inputs.colored (h : Inputs.{0}) (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (w : FibreScale.Ready n 40 Rebuilt.saving)
        (room : 3*(k+1) ≤ NameBoard.width n Rebuilt.saving), ∀ P Q : Table (Fin n),
      Rebuilt.Specification h.laws w P Q ∧ Colors.All.{u,v} h.laws w P Q room := by
  filter_upwards [h.concrete,Colors.eventually_width k
    (show 0 < Rebuilt.saving by norm_num [Rebuilt.saving])] with n t room
  obtain ⟨w,s⟩ := t
  exact ⟨w,room,fun P Q => ⟨s P Q,Colors.all h.laws w P Q room⟩⟩

end QIso.Supplement
