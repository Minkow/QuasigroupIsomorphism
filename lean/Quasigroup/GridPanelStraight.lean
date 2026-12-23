import Quasigroup.GridPanelLevi

/-! Realize the linear group on a vector space plus its dual. Exactly the opposite-sign root types occur, and the region on all indices is the full group. -/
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

variable (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I]

theorem simple_plays :
    letI := copied s I
    Plays s (MonoidHom.id (SpecialLinearGroup I K)) := by
  letI := copied s I
  intro i j ij x
  exact natural_plays s I ij x

theorem roots :
    letI := copied s I
    HasRoots (straight s I) false Set.univ := by
  letI := copied s I
  intro d f q i _ j _ ij x
  have a : f = opp d := q.resolve_left (by decide)
  subst f
  have u : push s d i (atom (opp d) j x) =
      Signed.step s d i j (weight s (opp d) x) := by rw [Signed.step,weight_invol]
  rw [u]
  cases d
  · rw [step_pos]
    exact ⟨_,Subgroup.mem_top _,simple_plays s I ij _⟩
  rw [step_neg]
  exact ⟨_,Subgroup.mem_top _,simple_plays s I ij.symm _⟩

theorem full :
    letI := copied s I
    (straight s I).region false Set.univ = ⊤ := by
  letI := copied s I
  apply BlockTest.generated
  intro i j ij x
  have a : acts (V I K) (BlockTest.move K ij x) = Signed.step s .pos i j x := by
    rw [step_pos]; exact simple_plays s I ij x
  exact Subgroup.subset_closure ⟨Subgroup.mem_top _,.pos,.neg,i,j,weight s .neg x,
    Or.inr rfl,trivial,trivial,ij,a⟩

def standard (K : Type u) [Field K] : Shape K :=
  ⟨RingEquiv.refl _,fun _ => rfl,1,one_mul (1 : K)⟩

end QIso.GridPanel

