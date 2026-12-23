import Quasigroup.DetectorColumn

/-! All translates of one scalar functional are imposed simultaneously. A basis may be chosen without regard to the residual action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable [Module (ZMod p) V] (T : Marker p H P s)
    (f : V →ₗ[ZMod p] ZMod p) (c : Column p H P A)
    (law : ∀ x ∈ D, Homogeneous (look f s x (P := P)))
    (inv : InvariantUnder H D) (inc : D ≤ E) (keep : InvariantUnder P E)

include law inv inc keep T
theorem linear [Module (ZMod p) A] {x : V} (hx : x ∈ D) :
    ∃ m : A →+ V, ∀ a, reads (E := E) f c s x a (m a) := by
  let l (g : H) := AddMonoidHom.mk'
    (fun a : A => look f s (g • x) (c.lift (g • a))) (by
      intro a b
      dsimp only
      rw [smul_add,c.add _ (law _ (inv g _ hx))])
  apply realize p (reads (E := E) f c s x)
  · refine ⟨(moved s E).zero_mem,?_⟩
    intro g
    rw [smul_zero,map_zero]
    exact (map_zero (l g)).symm
  · rintro a u b v ⟨h,e⟩ ⟨k,t⟩
    refine ⟨(moved s E).sub_mem h k,?_⟩
    intro g
    rw [smul_sub,map_sub,e g,t g]
    exact (map_sub (l g) a b).symm
  intro a
  refine ⟨delta s (delta (c.lift a).val x),delta_in s ?_,?_⟩
  · exact E.sub_mem (keep (c.lift a) _ (inc hx)) (inc hx)
  intro g
  exact (look_move T f c g a x (law _ (inv g x hx))).symm

end QIso.Detector

