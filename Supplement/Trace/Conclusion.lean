import Supplement.Trace.Latin
import Supplement.Trace.Grids
import Supplement.Colors.Conclusion

/-!
# Certificates for the actual answers

Each reader accepts precisely the indicated search record when the
corresponding answer is empty. The record stores the outer branching
instructions and terminal tags. It omits the internal computations of
the group subroutines. The length bound does not bound replay time.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Short Schreier Glue Follow KnownBoard Latin Colors
universe u v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Trace
variable {n c k : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (room : 3*(k+1) ≤ NameBoard.width n ε)

theorem Certificate.congr {r : Reader} {p : Bits} {P Q : Prop} {b : ℝ}
    (h : Certificate r p P b) (e : P ↔ Q) : Certificate r p Q b :=
  ⟨h.reads.iff e,h.length⟩

theorem plain_all : Checked (plain law w) (recordOf law w)
    (fun P Q => Rebuilt.answer law w P Q = none) (Rebuilt.limit n c ε) :=
  fun P Q => (plain_certificate law w P Q).congr (Rebuilt.rejects law w P Q).symm

theorem latin_all (a : Fin n × Fin n) (m : Mode) :
    Checked (fun P Q => plainLatin law w P Q a m) (fun P Q => latinCode law w P Q a m)
      (fun P Q => m.solve P Q a (Rebuilt.provider law w) = none) (Rebuilt.limit n c ε) := by
  intro P Q
  apply (plain_latin_certificate law w P Q a m).congr
  change (¬ ∃ g, m.Rel P Q g) ↔ m.solve P Q a (Rebuilt.provider law w) = none
  rw [Mode.solve_eq]
  exact (Colors.rejects (m.exact_answer (Miller.standard n) P Q a (Rebuilt.provider law w))).symm

variable {I : Type u} (r : I → ℕ) {C : I → Type v}

def ordinaryReader (f h : Tables (Fin n) r C) (P Q : Table (Fin n)) : Reader :=
  colored law w P Q (sourceRanks r f h k) (targetRanks r f h k)
    (ordinary_capacity w.core.big room)

theorem ordinary_all (b : ∀ i, r i ≤ k) (f h : Tables (Fin n) r C) :
    Checked (ordinaryReader law w room r f h) (recordOf law w)
      (fun P Q => (ordinary law w P Q room r f h).1 = none) (Rebuilt.limit n c ε) := by
  intro P Q
  apply (colored_certificate law w P Q (sourceRanks r f h k) (targetRanks r f h k)
    (ordinary_capacity w.core.big room)).congr
  exact (not_congr (exists_congr fun g => and_congr Iff.rfl (matches_ranks r f h b g))).trans
    (ordinary_correct law w P Q room r b f h).1.1.symm

def taggedReader (a : Fin n × Fin n) (m : Mode) (f h : Tables (Point (Fin n)) r C)
    (P Q : Table (Fin n)) : Reader :=
  coloredLatin law w P Q a m (sourceRanks r f h k) (targetRanks r f h k)
    (tagged_capacity w.core.big room)

theorem tagged_all (b : ∀ i, r i ≤ k) (a : Fin n × Fin n) (m : Mode)
    (f h : Tables (Point (Fin n)) r C) :
    Checked (taggedReader law w room r a m f h) (fun P Q => latinCode law w P Q a m)
      (fun P Q => (latin law w P Q room r a m f h).1 = none) (Rebuilt.limit n c ε) := by
  intro P Q
  apply (colored_latin_certificate law w P Q a m (sourceRanks r f h k) (targetRanks r f h k)
    (tagged_capacity w.core.big room)).congr
  exact (not_congr (exists_congr fun g => and_congr Iff.rfl (matches_ranks r f h b g))).trans
    (latin_correct law w P Q room r a m b f h).1.1.symm

structure All (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (room : 3*(k+1) ≤ NameBoard.width n ε) : Prop where
  tables : Checked (plain law w) (recordOf law w)
    (fun P Q => Rebuilt.answer law w P Q = none) (Rebuilt.limit n c ε)
  squares : ∀ (a : Fin n × Fin n) (m : Mode),
    Checked (fun P Q => plainLatin law w P Q a m) (fun P Q => latinCode law w P Q a m)
      (fun P Q => m.solve P Q a (Rebuilt.provider law w) = none) (Rebuilt.limit n c ε)
  coloredTables : ∀ {I : Type u} (r : I → ℕ) {C : I → Type v}, (∀ i, r i ≤ k) →
    ∀ f h : Tables (Fin n) r C,
      Checked (ordinaryReader law w room r f h) (recordOf law w)
        (fun P Q => (ordinary law w P Q room r f h).1 = none) (Rebuilt.limit n c ε)
  coloredSquares : ∀ {I : Type u} (r : I → ℕ) {C : I → Type v}, (∀ i, r i ≤ k) →
    ∀ (a : Fin n × Fin n) (m : Mode) (f h : Tables (Point (Fin n)) r C),
      Checked (taggedReader law w room r a m f h) (fun P Q => latinCode law w P Q a m)
        (fun P Q => (latin law w P Q room r a m f h).1 = none) (Rebuilt.limit n c ε)

theorem all : All.{u,v} law w room :=
  ⟨plain_all law w,latin_all law w,fun r => ordinary_all law w room r,
    fun r => tagged_all law w room r⟩

end Trace

theorem Inputs.certified (h : Inputs.{0}) (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (w : FibreScale.Ready n 40 Rebuilt.saving)
        (room : 3*(k+1) ≤ NameBoard.width n Rebuilt.saving),
      (∀ P Q : Table (Fin n),
        Rebuilt.Specification h.laws w P Q ∧ Colors.All.{u,v} h.laws w P Q room) ∧
      Trace.All.{u,v} h.laws w room := by
  filter_upwards [Inputs.colored.{u,v} h k] with n t
  obtain ⟨w,room,ok⟩ := t
  exact ⟨w,room,ok,Trace.all h.laws w room⟩

end QIso.Supplement
