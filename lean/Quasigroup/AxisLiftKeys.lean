import Quasigroup.AxisLiftDecode
import Quasigroup.AxisLiftPoints

/-! Generate the product of all retained linear groups from the coordinate lists. Duplicate primes retain their separate coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

theorem product_all {U T : Type u} [Group U] [Group T]
    (S : List U) (R : List T) (s : groupOf S = ⊤) (r : groupOf R = ⊤) :
    groupOf (S.map (MonoidHom.inl U T) ++ R.map (MonoidHom.inr U T)) = ⊤ := by
  let A := S.map (MonoidHom.inl U T)
  let B := R.map (MonoidHom.inr U T)
  have a : groupOf A ≤ groupOf (A ++ B) :=
    Subgroup.closure_mono fun _ m => List.mem_append_left _ m
  have b : groupOf B ≤ groupOf (A ++ B) :=
    Subgroup.closure_mono fun _ m => List.mem_append_right _ m
  apply top_unique
  rintro ⟨x,y⟩ _
  have u : (x,(1:T)) ∈ groupOf A := by
    unfold A
    rw [Sims.project,s]
    exact Subgroup.mem_map.mpr ⟨x,Subgroup.mem_top _,rfl⟩
  have v : ((1:U),y) ∈ groupOf B := by
    unfold B
    rw [Sims.project,r]
    exact Subgroup.mem_map.mpr ⟨y,Subgroup.mem_top _,rfl⟩
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using (groupOf (A ++ B)).mul_mem (a u) (b v)

def productKeys : ∀ l : List Axis.{u}, List (space l).T
  | [] => []
  | a::t => (productKeys t).map (MonoidHom.inl _ (AddAut a.V)) ++
    (keys a).map (MonoidHom.inr (space t).T _)

theorem product_gen (l : List Axis.{u}) : groupOf (productKeys l) = ⊤ := by
  induction l with
  | nil =>
    apply top_unique
    intro g _
    rw [Subsingleton.elim (α := PUnit.{u+1}) g 1]
    exact Subgroup.one_mem _
  | cons a t ih => exact product_all _ _ ih (whole a)

end QIso.AxisLift

