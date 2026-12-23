import Quasigroup.BatchBaseAccess
import Quasigroup.FibreActionBoard

/-! Reuse the action already constructed for comparing single batches. Restriction to root points together with the action on vectors is faithful on the plan group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow BatchBase
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))

def board : Board p.GroupOf where
  X := Domain A
  labels := alphabet _
  act :=
    letI := BatchBase.action a b o p
    MulAction.toPermHom _ _

omit [Fintype δ] in
theorem faithful : (board a b o p).Based := by
  letI := BatchBase.action a b o p
  intro g eq
  apply BatchBase.based a b o p g trivial
  intro x _
  exact Equiv.congr_fun eq x

include w ambient room in
theorem degree : (board a b o p).degree ≤ n+n^2 :=
  BatchBase.degree a w ambient room
end QIso.FibreAction

