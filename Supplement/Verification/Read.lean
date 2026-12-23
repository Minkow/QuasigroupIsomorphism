import Supplement.Verification.Colors
import Supplement.Verification.Direct
import Supplement.AllOrders.Threshold
import Supplement.Colors.Specification
import Quasigroup.LatinMenu

/-!
# Separate definitions of the four metered readers

None of these definitions constructs the record, the merged search
answer or the complete traversal used in the proof of the upper bound.
The source charge precedes the first instruction of each large query.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification.Read
open Equiv Schreier KnownBoard Latin Miller AllOrders Agenda
universe u v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

variable {n k : ℕ} (D : Cut k) {A : Type} [Fintype A]
  (F : Goal (Perm A)) (x : ℕ)

def initial : Meter :=
  many (fun g => pay (1+2*x) (close (fun _ => (false,0)) (Direct.attempt F g))) (Direct.choices A)

def select (fast : FibreScale.Ready n 40 Rebuilt.saving →
    3*(k+1) ≤ NameBoard.width n Rebuilt.saving → Meter) : Meter :=
  if t : D.threshold ≤ n then fast (D.high n t).1 (D.high n t).2 else initial F x

variable (law : Laws.{0} 40) (w : FibreScale.Ready n 40 Rebuilt.saving)
  (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)
  {I : Type u} (r : I → ℕ) {C : I → Type v}

def plain : Meter :=
  pay (Rebuilt.source w P)
    (walk (billed law w P Q) (fun _ => (false,0)) (Stack.fuel coeff n) .start)

def colored {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
    {Z : Type v} (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n Rebuilt.saving) : Meter :=
  pay (Rebuilt.source w P) (walk (retained (billed law w P Q))
    (testLeaf law w P Q f h cap) (Stack.fuel coeff n) .start)

def readQuery {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X]
    {Z : Type v} (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n Rebuilt.saving)
    (e : Entry (Fin n)) : Meter :=
  let d := standard n
  let R := rotate d Q e.1
  let t := origin d P R a e.2 e.1
  letI := MulAction.compHom X (slope d P a)
  colored law w (normalized d P a) (normalized d R e.2) f (fun x => h (t • x)) cap

def table : Meter :=
  select D (Stack.target P Q) 0 (n := n) fun w _ => plain law w P Q

def square : Meter :=
  select D (m.goal P Q) 0 (n := n) fun w _ =>
    many (fun e : Entry (Fin n) => plain law w (normalized (standard n) P a)
      (normalized (standard n) (rotate (standard n) Q e.1) e.2)) (m.menu (standard n))

def namedTable (s t : Colors.Labels (Fin n) k) : Meter :=
  select D (Colors.restrict (Stack.target P Q) s t)
    (Nat.card (Colors.Positions (Fin n) k)) (n := n) fun w room =>
      colored law w P Q s t (Colors.ordinary_capacity w.core.big room)

def coloredTable (f h : Colors.Tables (Fin n) r C) : Meter :=
  namedTable D law P Q (Colors.sourceRanks r f h k) (Colors.targetRanks r f h k)

def namedSquare (s t : Colors.Labels (Point (Fin n)) k) : Meter :=
  select D (Colors.restrict (m.goal P Q) s t)
    (Nat.card (Colors.Positions (Point (Fin n)) k)) (n := n) fun w room =>
      many (readQuery law w P Q a s t (Colors.tagged_capacity w.core.big room))
        (m.menu (standard n))

def coloredSquare (f h : Colors.Tables (Point (Fin n)) r C) : Meter :=
  namedSquare D law P Q a m (Colors.sourceRanks r f h k) (Colors.targetRanks r f h k)

end QIso.Supplement.Verification.Read
