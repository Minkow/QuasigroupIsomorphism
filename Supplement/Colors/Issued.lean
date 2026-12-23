import Supplement.Colors.Filter
import Supplement.Colors.Leaves
import Quasigroup.RebuiltOrder

/-!
# Recovering the registers of the completed table

The output of the frozen terminal is the stored sheet. The done case
therefore has exactly the register required to compare colors on this
coset, including any points absent from earlier partial tables.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue Follow Agenda Geometry KnownBoard PrimeCuts Stack
universe u
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ}

section
variable {α : Type u} [Fintype α] {P Q : Table α} {s : Scale}
  (law : Laws.{u} c) (w : FibreScale.Ready n c ε) (b : Agenda.Setup α n (tableZ n ε) s)
  (x : α) (plan : Route n (tableZ n ε) (Agenda.initial P x))

def saved {X : Rebuilt.Vertex P Q s n c ε} {r : Answer α}
    (e : Rebuilt.program law w b (Follow.reference P Q) x plan X = .stop (some r)) :
    Registers r.2 n c ε := by
  cases X with
  | start =>
    simp only [Rebuilt.program,Function.comp_apply,Rebuilt.instrument] at e
    contradiction
  | @live C valid u V l fit cert =>
    cases u with
    | done a =>
      simp only [Rebuilt.program,Function.comp_apply,Rebuilt.instrument,Rebuilt.inspect,
        Instruction.stop.injEq] at e
      have room := Rebuilt.room_of b valid fit
      exact ⟨l,cert.data,room,PointCode.paid law b.ambient room V.sheet cert r.1 r.2 e⟩
    | more =>
      simp only [Rebuilt.program,Function.comp_apply,Rebuilt.instrument,Rebuilt.inspect,
        Rebuilt.next,Rebuilt.branch] at e
      split at e <;> cases e

end

variable (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))

def script := Rebuilt.program law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path

def leaves := collect (Stack.run (tagged (script law w P Q)) (fuel coeff n) .start)

theorem erasure :
    (leaves law w P Q).map Leaf.out = collect (Rebuilt.search law w P Q) :=
  erased (script law w P Q) _ _

theorem calls_le : (leaves law w P Q).length ≤ (Rebuilt.search law w P Q).nodes :=
  count (script law w P Q) _ _

def access (a : Leaf (script law w P Q)) : Registers a.out.2 n c ε :=
  saved law w (Tally.standard w.core.ready) (Follow.root w.core.ready)
    (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path a.issued

theorem covers (g : Perm (Fin n)) :
    P.Iso Q g ↔ ∃ a ∈ leaves law w P Q, represents a.out g := by
  have h := Rebuilt.correct law w (Tally.standard w.core.ready) (Follow.reference P Q)
    (Follow.root w.core.ready) (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path
  have e := enough_fuel (Tally.standard w.core.ready).positive (Tally.standard w.core.ready).d_eq
    (le_refl (coeff:ℝ))
  exact ((h.spec g).trans (h.price.correct h.fresh h.local_eq e g)).trans
    (all_iff (script law w P Q) (fuel coeff n) .start (fun y => represents y g))

end QIso.Supplement.Colors
