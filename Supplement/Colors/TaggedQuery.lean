import Supplement.Colors.Price
import Quasigroup.LatinSifts

/-!
# Pulling back a color action along the source lift

For a target origin and a role permutation the lift of a symbol map s
is the target offset multiplied by the source homomorphism evaluated
at s. Only the target coloring uses the offset. This applies to tuples
with arbitrary interleavings of the three roles.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors.Tagged
open Equiv Short Schreier Glue Follow KnownBoard Latin Miller
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (a : Fin n × Fin n) (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def query (e : Entry (Fin n)) : State (Perm (Fin n)) × ℕ :=
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  let b := fun x => h (r • x)
  (Colors.answer law w (normalized d P a) (normalized d R e.2) f b cap,
   Colors.total law w (normalized d P a) (normalized d R e.2) f b cap)

theorem query_iff (e : Entry (Fin n)) (s : Perm (Fin n)) :
    (reply (query law w P Q a f h cap e).1).denotes s ↔
    (normalized (standard n) P a).Iso
      (normalized (standard n) (rotate (standard n) Q e.1) e.2) s ∧
    Preserves f h (act e.1 (extend (standard n) P (rotate (standard n) Q e.1) a e.2 s)) := by
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  have ok := (Records.matches_iff _ _).mp
    (Colors.exact_answer law w (normalized d P a) (normalized d R e.2) f (fun x => h (r • x)) cap)
  refine (ok s).symm.trans (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro x
  change (f x = h (r • (slope d P a s • x))) ↔ (f x = h (act e.1 (extend d P R a e.2 s) • x))
  rw [←mul_smul,show r * slope d P a s = _ from lift_eq d P R a e.2 s e.1]

theorem query_short (e : Entry (Fin n)) {s : Perm (Fin n)} {L : List (Perm (Fin n))}
    (t : (query law w P Q a f h cap e).1 = some (s,L)) : L.length ≤ Mode.childLimit n := by
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  exact (Colors.short law w (normalized d P a) (normalized d R e.2) f
    (fun x => h (r • x)) cap t).2.2

theorem query_charge (m : Mode) (e : Entry (Fin n)) :
    (((query law w P Q a f h cap e).2 + Tally.overhead n : ℕ) : ℝ) * (m.calls n : ℝ) ≤
      Rebuilt.limit n c ε := by
  let d := standard n
  let R := rotate d Q e.1
  let r := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  exact Colors.weighted_bound law w (normalized d P a) (normalized d R e.2) f
    (fun x => h (r • x)) cap (Tally.factor m)

def send (e : Entry (Fin n)) : State (Perm (Point (Fin n))) :=
  let d := standard n
  Records.shift (origin d P (rotate d Q e.1) a e.2 e.1)
    (Sims.push (slope d P a) (query law w P Q a f h cap e).1)

theorem send_iff (e : Entry (Fin n)) (g : Perm (Point (Fin n))) :
    (reply (send law w P Q a f h cap e)).denotes g ↔
      ∃ s, ((normalized (standard n) P a).Iso
            (normalized (standard n) (rotate (standard n) Q e.1) e.2) s ∧
        Preserves f h (act e.1 (extend (standard n) P (rotate (standard n) Q e.1) a e.2 s))) ∧
        act e.1 (extend (standard n) P (rotate (standard n) Q e.1) a e.2 s) = g := by
  dsimp only [send]
  rw [Records.shift_eq,Sims.push_iff]
  exact exists_congr fun s => and_congr (query_iff law w P Q a f h cap e s) (by
    rw [eq_inv_mul_iff_mul_eq,lift_eq])

theorem send_short (e : Entry (Fin n)) {r : Perm (Point (Fin n))}
    {L : List (Perm (Point (Fin n)))} (t : send law w P Q a f h cap e = some (r,L)) :
    L.length ≤ Mode.childLimit n := by
  unfold send at t
  cases u : (query law w P Q a f h cap e).1 with
  | none => rw [u] at t; contradiction
  | some y =>
    obtain ⟨s,M⟩ := y
    rw [u] at t
    have v := congrArg (Option.map (·.2.length)) t
    simp [Records.shift,Sims.push] at v
    exact v.symm.trans_le (query_short law w P Q a f h cap e u)

end QIso.Supplement.Colors.Tagged
