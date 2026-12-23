import Quasigroup.RebuiltCover
import Quasigroup.RebuiltFirst
import Quasigroup.FollowDriver

/-! Search states carry the available evidence about the actual group, along with the source route. The cost potential still depends only on the source configuration. -/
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
variable (law : Laws.{u} c) (w : Room n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
open Stack
variable (t : Terminal P Q)

inductive Vertex (P Q : Table α) (s : Scale) (n c : ℕ) (ε : ℝ) : Type (u+1)
  | start
  | live {C : Config P} (ok : C.Proper s) (r : Route n (tableZ n ε) C) (V : View C Q)
      (l : List Axis.{u}) (fit : Follow.Fits s C.stage.level l)
      (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))

def measure : Vertex P Q s n c ε → Option (Stack.State s)
  | .start => none
  | .live (C := C) h _ _ _ _ _ => some (C.state h)

def accepts : Vertex P Q s n c ε → Perm α → Prop
  | .start,g => P.Iso Q g
  | .live _ _ V _ _ _,g => g ∈ V.live

def branch (ok : D.Proper s) (r : Route n (tableZ n ε) D)
    (fit : Follow.Fits s D.stage.level l) (xs : List (View D Q))
    (paid : ∀ v ∈ xs, PointCode.Record v.sheet l (Follow.price n (tableZ n ε))) :
    Instruction (Vertex P Q s n c ε) (Answer α) :=
  if a : 0 < xs.length then .fork xs.length a fun i =>
    .live ok r (xs.get i) l fit (paid _ (xs.get_mem i))
  else .stop none

theorem branch_ok (ok : D.Proper s) (r : Route n (tableZ n ε) D)
    (fit : Follow.Fits s D.stage.level l) (xs : List (View D Q))
    (paid : ∀ v ∈ xs, PointCode.Record v.sheet l (Follow.price n (tableZ n ε))) (g : Perm α) :
    (branch (c := c) ok r fit xs paid).means represents accepts g ↔ ∃ v ∈ xs, g ∈ v.live := by
  unfold branch
  split
  next a =>
    change (∃ i : Fin xs.length, g ∈ (xs.get i).live) ↔ _
    constructor
    · rintro ⟨i,h⟩
      exact ⟨xs.get i,xs.get_mem i,h⟩
    rintro ⟨v,e,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
    exact ⟨i,h⟩
  next a =>
    have u : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Instruction.means,u]

end QIso.Rebuilt

