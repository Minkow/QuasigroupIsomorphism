import Quasigroup.DetectorLinear

/-! The transported section is represented in Hom of a single column into the moving part. Stability uses the entire orbit of the chosen functional. -/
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

def indirect [Module (ZMod p) A] (stable : InvariantUnder H E)
    (ne : ∃ x ∈ D, ∃ a : A, look f s x (c.lift a) ≠ 0) :
    Reading H D (maps A (moved s E)) where
  rel x m := ∀ a, reads (E := E) f c s x a (m a)
  zero := by
    intro a
    refine ⟨(moved s E).zero_mem,?_⟩
    intro g
    simp [look]
  sub := by
    intro x y m n h k a
    refine ⟨(moved s E).sub_mem (h a).1 (k a).1,?_⟩
    intro g
    rw [AddMonoidHom.sub_apply,smul_sub,map_sub,(h a).2,(k a).2,smul_sub]
    exact (map_sub (Marker.entry (s := s) f _) _ _).symm
  equiv := by
    intro g x m h a
    refine ⟨moved_stable stable T.commutes g _ (h (g⁻¹ • a)).1,?_⟩
    intro k
    have w := (h (g⁻¹ • a)).2 (k*g)
    rwa [mul_smul,mul_smul,mul_smul,smul_inv_smul] at w
  lands := fun h a => (h a).1
  total := fun _ hx => linear T f c law inv inc keep hx
  sees := by
    obtain ⟨x,k,a,n⟩ := ne
    refine ⟨x,k,fun z => n ?_⟩
    exact (reads_at f c (z a)).symm.trans (map_zero f)

end QIso.Detector

