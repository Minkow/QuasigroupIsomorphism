import Quasigroup.PointCodeFunded
import Quasigroup.SweepRetain

/-! The measured motion has an old domain I. On I every parameter is literal, with a common image J. The complementary padding is unconstrained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

open Grow Sweep
variable {A B A' B' I J : Set α} {U W : Finset α} {r : Perm α} {L : List (Perm α)}
    {P Q : Table α}

structure Literal (F : Motion s ↥A ↥B) (I J : Set α) : Prop where
  inside : I ⊆ A
  range : ∀ g, Has s g → g '' I = J
  same : ∀ g (h : Has s g) (x : ↥A), x.val ∈ I → (F.act g h x).val = g x.val

variable {F : Motion (some (r,L)) ↥U ↥W}

omit [Fintype α] in
theorem stays (h : Literal F I J) (g : groupOf L) {x : α} (m : x ∈ I) : g.val x ∈ I := by
  have a : (r*g.val) x ∈ J :=
    (h.range _ (Motion.move r g)).subset (Set.mem_image_of_mem _ m)
  obtain ⟨y,i,e⟩ := (h.range _ (Motion.base r L)).symm.subset a
  exact (r.injective e : y = g.val x) ▸ i

omit [Fintype α] in
theorem display (h : Literal F I J) (g : groupOf L) : Set.EqOn (F.display g) g.val I := by
  intro x m
  let a : ↥U := ⟨x,h.inside m⟩
  let b : ↥U := ⟨g.val x,h.inside (stays h g m)⟩
  have e : F.slope g a = b := by
    apply F.front.injective
    rw [F.slope_act]
    apply Subtype.ext
    exact (h.same _ (Motion.move r g) a m).trans
      (h.same _ (Motion.base r L) b (stays h g m)).symm
  change Padding.push U (F.slope g) a.val = b.val
  rw [Padding.inside,e]

variable (F' : Motion s ↥U ↥W)

theorem Literal.translation (h : Literal F' I J) (g : Perm α) (z : Has F'.write g) :
    g '' I = J := by
  obtain ⟨⟨r,t,e⟩,_⟩ := (F'.write_iff g).mp z
  have u : Set.EqOn g r I := fun x m => (e ⟨x,h.inside m⟩).symm.trans
    (h.same r t _ m)
  exact (Set.EqOn.image_eq u).trans (h.range _ t)

end QIso.PointCode

