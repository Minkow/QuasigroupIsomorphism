import Quasigroup.RebuiltNext

/-! Execute the finite agenda on the newly stored presentations. The cost and the instruction are the two projections of a single function. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
open Stack
variable (t : Terminal P Q)
variable (x : α) (plan : Route n (tableZ n ε) (Agenda.initial P x))

def inspect {C : Config P} (h : C.Proper s) (r : Route n (tableZ n ε) C)
    (V : View C Q) (f : Follow.Fits s C.stage.level l)
    (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε))) :
    Instruction (Vertex P Q s n c ε) (Answer α) × Report α s n c ε :=
  match r with
  | .done p => (.stop (t.finish p V),leaf b c)
  | .more e q => next law w b h e q V f cert

def instrument : Vertex P Q s n c ε →
    Instruction (Vertex P Q s n c ε) (Answer α) × Report α s n c ε
  | .start =>
    (.fork (Fintype.card α) (Fintype.card_pos_iff.mpr ⟨x⟩) (fun i =>
      let y := (Fintype.equivFin α).symm i
      .live (initial_proper P b x) plan (root law w.core b P Q x y).view []
        (Follow.Fits.empty s (logCount_nonneg _)) (root_paid law w.core b P Q x y)),
      opening law w.core b P Q x)
  | .live h r V _ f cert => inspect law w b t h r V f cert

def program : Script (Vertex P Q s n c ε) (Answer α) :=
  Prod.fst ∘ instrument law w b t x plan

theorem legal : Legal (program law w b t x plan) measure := by
  intro X
  cases X with
  | start => exact fun _ => Local.beginHere _ rfl b.upper
  | @live C h r V l f cert =>
    cases r with
    | done => exact True.intro
    | @more C D k e q =>
      simp only [program,Function.comp_apply,instrument,inspect,next,branch]
      split
      · exact fun _ => limited law w b h e V f cert
      exact True.intro

end QIso.Rebuilt

