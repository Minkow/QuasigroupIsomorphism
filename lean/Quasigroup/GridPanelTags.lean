import Quasigroup.GridPanelPlays

/-! The signed marker belongs to its assigned packed lane, with the same embedding used in the tests. -/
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

variable (b : Fin r) (law : Plays s f)
    {F : Component s I G} {form : Bool} (B : HasRoots F form Set.univ)
    (all : F.D = ⊤)

include law all in
theorem tag (t : Fin 3) (d : Side) :
    B.tag (reserve (positions e h b) t) d ∈ row e h f p t := by
  obtain ⟨x,hx,u⟩ := step_on e h f b law t d (by decide : (0 : Fin 2) ≠ 1)
    (1 : ZMod p) 1 (map_one _) (map_one _)
  obtain ⟨y,hy,v⟩ := step_on e h f b law t d (by decide : (1 : Fin 2) ≠ 0)
    (-1 : ZMod p) (-1) (by rw [map_neg,map_one]) (by rw [map_neg,map_one])
  have a : B.tag (reserve (positions e h b) t) d = x*y := by
    apply F.same (B.in_factor _ _) (by rw [all]; exact Subgroup.mem_top _)
    rw [B.tag_eq,map_mul,u,v]; rfl
  rw [a]
  exact Subgroup.mul_mem _ hx hy

include law all in
theorem installed [Finite K] [Module (ZMod p) K] (t : Fin 3) (d : Side) :
    (panel B (positions e h b) p).a t d ∈ row e h f p t :=
  tag e h f b law B all t d

end QIso.GridPanel

