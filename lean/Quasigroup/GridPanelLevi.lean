import Quasigroup.GridPanelTags
import Quasigroup.HyperbolicCoordinateSpan

/-! The Levi action is the required signed action, including the coefficient on the dual side. Its restriction to the linear group is faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r l : ℕ} [Fact p.Prime] [CharP K p]
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8000

open Hyperbolic SignedPanel
variable (e : I ≃ Fin 2 × PairIndex (Fin m)) (h : 6*r ≤ 4*m)

open Parabolic Parabolic.Side Detection Signed
variable {G : Type w} [Group G] {s : Shape K} [DistribMulAction G (V I K)]
    (f : SpecialLinearGroup I K →* G)

set_option synthInstance.maxHeartbeats 155000
set_option maxHeartbeats 1450000

def natural (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    SpecialLinearGroup I K →* elementaryGroup s I :=
  (levi s).codRestrict _ (levi_mem s)

theorem natural_plays (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    Plays s (natural s I) := by
  intro i j ij x
  obtain ⟨g,m,t⟩ := (has_roots s I).move .pos (Set.mem_univ i) (Set.mem_univ j) ij
    (Set.Subset.refl _) x
  rw [Signed.step_pos] at t
  have a : Tracks (BlockTest.move K ij x) (natural s I (BlockTest.move K ij x)) :=
    ⟨(levi_tracks s _).first,(levi_tracks s _).left⟩
  have u := a.unique (F := concrete s I) (Tracks.elementary ij t) (Subgroup.mem_top _)
    ((concrete s I).sub _ _ m)
  rw [u,t]

def copied (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    DistribMulAction (SpecialLinearGroup I K) (V I K) :=
  DistribMulAction.compHom _ (natural s I)

def straight (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    letI := copied s I
    Component s I (SpecialLinearGroup I K) :=
  letI := copied s I
  { D := ⊤
    normal := inferInstance
    inj := fun g _ e => levi_injective s (by rw [map_one]; exact LinearEquiv.ext e)
    iso := fun g => (safe (levi_mem s g)).form }

end QIso.GridPanel

