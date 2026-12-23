import Supplement.Verification.Colors
import Supplement.Trace.Latin

/-!
# Summing the verification charges over origins and role permutations

The stream has one end test for the whole menu. Charging one per entry
is an upper bound because the menu is nonempty.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification
open Equiv Short Follow KnownBoard Latin Miller
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

theorem menu_bound {I : Type} {R : I → Trace.Reader} (f : ∀ i, Account (R i))
    (l : List I) {r : ℕ} {b : ℝ} (size : l.length = r) (pos : 0 < r)
    (h : ∀ i, ((f i).count : ℝ)*r ≤ b) :
    ((Account.menu f l).count : ℝ) ≤ b := by
  have le : (Account.menu f l).count ≤ (l.map (fun i => (f i).count)).sum := by
    simp only [Account.count,Account.menu]
    rw [Tally.sum_pad (fun i => (f i).bill) 1 l,size,mul_one]
    exact Nat.add_le_add_left pos _
  apply (Nat.cast_le.mpr le).trans
  have t := Colors.Tagged.sum_bound (fun i => (f i).count) l h
  rw [size,mul_comm _ b] at t
  exact le_of_mul_le_mul_right t (by exact_mod_cast pos)

variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)

def plainLatin : Account (Trace.plainLatin law w P Q a m) :=
  Account.menu (fun e : Entry (Fin n) => plain law w (normalized (standard n) P a)
    (normalized (standard n) (rotate (standard n) Q e.1) e.2)) (m.menu (standard n))

theorem positive (hn : 0 < n) : 0 < m.calls n :=
  Nat.mul_pos (by cases m <;> decide) (pow_pos hn _)

theorem plain_latin_bound :
    ((plainLatin law w P Q a m).count : ℝ) ≤ 2 * Rebuilt.limit n c ε :=
  menu_bound (fun e : Entry (Fin n) => plain law w (normalized (standard n) P a)
    (normalized (standard n) (rotate (standard n) Q e.1) e.2)) _ m.size (positive m (by have := w.core.big; omega))
    (fun e => plain_weighted law w (normalized (standard n) P a)
      (normalized (standard n) (rotate (standard n) Q e.1) e.2) (Tally.factor m))

variable {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X] {Z : Type v}
  (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def readQuery (e : Entry (Fin n)) : Account (Trace.readQuery law w P Q a f h cap e) :=
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  colored law w (normalized d P a) (normalized d R e.2) f (fun x => h (r • x)) cap

theorem query_bound (e : Entry (Fin n)) :
    ((readQuery law w P Q a f h cap e).count : ℝ) * m.calls n ≤ 2 * Rebuilt.limit n c ε := by
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  exact color_weighted law w (normalized d P a) (normalized d R e.2) f
    (fun x => h (r • x)) cap (Tally.factor m)

def coloredLatin : Account (Trace.coloredLatin law w P Q a m f h cap) :=
  Account.menu (readQuery law w P Q a f h cap) (m.menu (standard n))

theorem colored_latin_bound :
    ((coloredLatin law w P Q a m f h cap).count : ℝ) ≤ 2 * Rebuilt.limit n c ε :=
  menu_bound (readQuery law w P Q a f h cap) _ m.size (positive m (by have := w.core.big; omega))
    (query_bound law w P Q a m f h cap)

end QIso.Supplement.Verification
