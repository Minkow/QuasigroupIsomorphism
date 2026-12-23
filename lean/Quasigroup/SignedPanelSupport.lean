import Quasigroup.SignedPerfect
import Quasigroup.SignedIndexOmitted
import Quasigroup.CentralOrbitPanel

/-! Localize a radical to the retained indices and a single pair. The unrestricted radical need not commute with the markers of the other two pairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SignedPanel
open Parabolic Parabolic.Side Detection Moving Signed CentralOrbit
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {s : Shape K} {i j k l : I} {d e : Side} {G : Type w} [Group G] [DistribMulAction G (V I K)]
    {F : Component s I G} {form : Bool} {J : Set I}
    (h : HasRoots F form Set.univ) (E : Reserve Set.univ J i j)
set_option maxHeartbeats 640000

def block (J : Set I) (i j : I) := J ∪ {i,j}

def part (F : Component s I G) (form : Bool) (J : Set I) (i j : I) (d : Side) :=
  F.radicals d i j ⊓ F.region form (block J i j)

omit [Fintype I] [DecidableEq I] in
theorem pair : ({i,j} : Set I) ⊆ block J i j := Set.subset_union_right

omit [Fintype I] [DecidableEq I] in
theorem rest : J ⊆ block J i j := Set.subset_union_left

variable [Finite K]
include h E in
theorem stable (d : Side) (u : G) (m : u ∈ part F form J i j d) :
    h.tag E d*u*(h.tag E d)⁻¹ ∈ part F form J i j d := by
  have t : h.tag E d ∈ F.region form (block J i j) := F.restrict pair (h.tag_mem E d)
  exact ⟨F.stable (adapted_turn (h.tag_eq E d) E.separate) u m.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ t m.2) (Subgroup.inv_mem _ t)⟩

include E in
theorem normal (d : Side) (g : G) (mg : g ∈ F.region form J)
    (u : G) (m : u ∈ part F form J i j d) : g*u*g⁻¹ ∈ part F form J i j d := by
  have t : g ∈ F.region form (block J i j) := F.restrict rest mg
  have a := E.anchor _ mg
  exact ⟨F.stable (stable_plane (F.iso g) (fun x => (a d x).1) (fun x => (a d x).2)) u m.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ t m.2) (Subgroup.inv_mem _ t)⟩

end QIso.SignedPanel

