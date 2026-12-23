import Supplement.Trace.Menu
import Supplement.Trace.Colored
import Supplement.Colors.TaggedPrice

/-!
# One stream for all normalized comparisons

The reader runs in menu order. The next query starts at the suffix
returned by its predecessor. Neither the number of queries nor the
points to try are chosen by the sender.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Trace
open Equiv Short Glue Follow KnownBoard Colors Latin Miller
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)

def queryCode (e : Entry (Fin n)) :=
  recordOf law w (normalized (standard n) P a)
    (normalized (standard n) (rotate (standard n) Q e.1) e.2)

def latinCode := (m.menu (standard n)).flatMap (queryCode law w P Q a)

theorem latin_bound : ((latinCode law w P Q a m).length : ℝ) ≤ Rebuilt.limit n c ε := by
  have pn : 0 < n := lt_of_lt_of_le (by decide) w.core.big
  have pos : 0 < m.calls n := Nat.mul_pos (by cases m <;> decide) (pow_pos pn _)
  let t := fun e => (queryCode law w P Q a e).length
  have h (e : Entry (Fin n)) : (t e : ℝ) * (m.calls n : ℝ) ≤ Rebuilt.limit n c ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ (t e))) (by positivity)).trans
      (length_weighted law w (normalized (standard n) P a)
        (normalized (standard n) (rotate (standard n) Q e.1) e.2) (Tally.factor m))
  have v := Tagged.sum_bound t (m.menu (standard n)) h
  rw [Mode.size,mul_comm _ (Rebuilt.limit n c ε)] at v
  rw [latinCode,List.length_flatMap]
  exact le_of_mul_le_mul_right v (by exact_mod_cast pos)

def plainLatin := sequence (fun e : Entry (Fin n) =>
  plain law w (normalized (standard n) P a)
    (normalized (standard n) (rotate (standard n) Q e.1) e.2)) (m.menu (standard n))

theorem plain_latin_certificate :
    Certificate (plainLatin law w P Q a m) (latinCode law w P Q a m)
      (¬ ∃ g, m.Rel P Q g) (Rebuilt.limit n c ε) := by
  refine ⟨?_,latin_bound law w P Q a m⟩
  have h (e : Entry (Fin n)) :
      Reads (plain law w (normalized (standard n) P a)
        (normalized (standard n) (rotate (standard n) Q e.1) e.2))
        (queryCode law w P Q a e) (Denied P Q a (fun _ => True) e) := by
    apply (plain_reads law w _ _).iff
    simp [Denied]
  exact (menu_reads P Q a m (fun _ => True) h).iff (by simp)

variable {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X]
  {Z : Type v} (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def readQuery (e : Entry (Fin n)) : Reader :=
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  colored law w (normalized d P a) (normalized d R e.2) f (fun x => h (r • x)) cap

theorem read_query (e : Entry (Fin n)) :
    Reads (readQuery law w P Q a f h cap e) (queryCode law w P Q a e)
      (Denied P Q a (Preserves f h) e) := by
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  apply (colored_reads law w (normalized d P a) (normalized d R e.2)
    f (fun x => h (r • x)) cap).iff
  apply not_congr
  apply exists_congr
  intro s
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  change (f x = h (r • (slope d P a s • x))) ↔ (f x = h (act e.1 (extend d P R a e.2 s) • x))
  rw [←mul_smul,show r * slope d P a s = _ from lift_eq d P R a e.2 s e.1]

def coloredLatin := sequence (readQuery law w P Q a f h cap) (m.menu (standard n))

theorem colored_latin_certificate :
    Certificate (coloredLatin law w P Q a m f h cap) (latinCode law w P Q a m)
      (¬ ∃ g, m.Rel P Q g ∧ Preserves f h g) (Rebuilt.limit n c ε) :=
  ⟨menu_reads P Q a m (Preserves f h) (read_query law w P Q a f h cap),
    latin_bound law w P Q a m⟩

end QIso.Supplement.Trace
