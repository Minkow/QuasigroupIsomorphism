import Quasigroup.KnownBoardInput
import Quasigroup.InsideList

/-! One lift of each visible generator suffices. Projection of the resulting subgroup is onto, although that subgroup may omit most of the original witness fiber. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable {Γ : Type u} [Group Γ] (E : Cover G Γ) (S : List G)
    (gen : groupOf S = ⊤) (lift : G → Γ)
    (valid : ∀ g ∈ S, (g,lift g) ∈ E.joint)

def pairs (S : List G) (lift : G → Γ) := S.map fun g => (g,lift g)

theorem pairs_map : (pairs S lift).map (MonoidHom.fst G Γ) = S := by
  rw [pairs,List.map_map]
  change S.map id = S
  simp

omit [Group G] [Group Γ] in
theorem pairs_length : (pairs S lift).length = S.length := List.length_map _

def restrict (S : List G) (gen : groupOf S = ⊤) (lift : G → Γ) : Cover G Γ where
  joint := groupOf (pairs S lift)
  full g := by
    have h : g ∈ (groupOf (pairs S lift)).map (MonoidHom.fst G Γ) := by
      rw [← Sims.project,pairs_map,gen]
      exact Subgroup.mem_top _
    obtain ⟨⟨x,y⟩,m,e⟩ := Subgroup.mem_map.mp h
    change x = g at e
    exact ⟨y,e ▸ m⟩

theorem restrict_keys :
    groupOf (internal (pairs S lift) : List (restrict S gen lift).joint) = ⊤ :=
  internal_all _

include valid in
theorem restrict_le : (restrict S gen lift).joint ≤ E.joint := by
  apply (Subgroup.closure_le _).mpr
  intro x h
  obtain ⟨g,i,rfl⟩ := List.mem_map.mp h
  exact valid g i

end QIso.KnownBoard

