import Quasigroup.RebuiltEvent

/-! Transfer coverage and the hidden-group certificate at the list actually returned by each replacement. No equality of coset representatives is used. -/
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
variable (e : Event n (tableZ n ε) C D k) (V : View C Q) 
    (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))
    (nextRoom : Carry.volume (nextAxes e l) ≤ 2*Real.logb 2 n)

def children := (request law w b room e V cert nextRoom).release k

theorem branch_count : (children law w b room e V cert nextRoom).length ≤ k :=
  (equal_length (released law w b room e V cert nextRoom)).trans_le (respond b.ambient e V).count

theorem branch_cover (g : Perm α) :
    g ∈ V.live ↔ ∃ u ∈ children law w b room e V cert nextRoom, g ∈ u.live := by
  have r := released law w b room e V cert nextRoom
  rw [(respond b.ambient e V).union_iff]
  constructor
  · rintro ⟨v,i,t⟩
    obtain ⟨u,h,p⟩ := reverse r v i
    exact ⟨u,h,p.same.symm.subset t⟩
  rintro ⟨u,i,t⟩
  obtain ⟨v,h,p⟩ := forward r u i
  exact ⟨v,h,p.same.subset t⟩

def branch_paid (u : View D Q) (i : u ∈ children law w b room e V cert nextRoom) :
    PointCode.Record u.sheet (nextAxes e l) (Follow.price n (tableZ n ε)) := by
  refine ⟨PointCode.step e cert.data,?_⟩
  obtain ⟨v,h,p⟩ := forward (released law w b room e V cert nextRoom) u i
  exact p.transfer (PointCode.update b.ambient b.ready.largeZ.pos e cert.good h)

end QIso.Rebuilt

