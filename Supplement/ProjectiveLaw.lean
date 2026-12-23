import Supplement.FullTransport
import Quasigroup.PrimeBridgePull

/-!
# Reduction of Proposition 9.4 to classical matrix group inputs

The remaining inputs refer only to the derived subgroups of four explicitly
defined families. The first compares two full groups without a prescribed
map. The second is an automorphism statement about a single projective group.
Neither mentions the search, a tensor problem, or the prime-field dual.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Twins Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w

abbrev Derived {A : Type v} [Group A] (H : Subgroup A) := ↥⁅H,H⁆
abbrev Projectivization {A : Type v} [Group A] (H : Subgroup A) :=
  Derived H ⧸ center (Derived H)

/-- Both classification inputs are only needed for nonabelian simple quotients. -/
def SimpleImage {A : Type v} [Group A] (H : Subgroup A) : Prop :=
  IsSimpleGroup (Projectivization H) ∧ Diagonal.Nonabelian (Projectivization H)

theorem simple_image {G : Type u} [Group G] {A : Type v} [Group A] {H : Subgroup A}
    (e : G ≃* Derived H) (q : Moving.Quasi G) : SimpleImage H := by
  letI := q.simple
  let φ := centralQuotient e
  refine ⟨φ.symm.isSimpleGroup,?_⟩
  obtain ⟨x,y,h⟩ := Factors.PrimeBridge.nonabelian q
  refine ⟨φ x,φ y,fun t => h (φ.injective ?_)⟩
  rw [map_mul,map_mul,t]

/-- The consequence of identification of the large rows, followed by
a choice of common coordinates. No prescribed map has to be realized. -/
def Identification (p : ℕ) : Prop :=
  ∀ (K V : Type v) [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] (J : Subgroup (V ≃ₗ[K] V)),
  ∀ (L W : Type w) [Field L] [Finite L] [CharP L p] [AddCommGroup W] [Finite W]
    [Module L W] (D : Subgroup (W ≃ₗ[L] W)),
    35 < finrank K V → 35 < finrank L W → Classical K V J → Classical L W D →
    SimpleImage J → SimpleImage D → Nonempty (Projectivization J ≃* Projectivization D) → inCommon J D

/-- Semilinear description on points or on hyperplanes, for a single
standard group. The exceptional dimensions 4 and 8 are excluded. -/
def Automorphisms (p : ℕ) : Prop :=
  ∀ (K V : Type v) [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] (J : Subgroup (V ≃ₗ[K] V)),
    35 < finrank K V → Classical K V J → SimpleImage J →
    LineAutomorphisms (⁅J,J⁆ : Subgroup _).subtype

theorem projective_of_matrix_groups (p : ℕ) [Fact p.Prime]
    (identify : Identification.{v,v} p) (aut : Automorphisms.{v} p) :
    ProjectiveLaw.{u,v,w} p := by
  intro Q R S r s α
  obtain ⟨M⟩ := matrix_image r
  obtain ⟨N⟩ := matrix_image s
  letI : Nontrivial Q.X := finrank_pos_iff.mp r.positive
  let β := ((centralQuotient M.identify).symm.trans α).trans (centralQuotient N.identify)
  have sj : SimpleImage M.J := simple_image M.identify r.quasi
  have sd : SimpleImage N.J := simple_image N.identify s.quasi
  have common := identify M.K Q.X M.J N.K Q.flip.X N.J M.degree N.degree M.kind N.kind sj sd ⟨β⟩
  have h : LineAutomorphisms M.rep :=
    MatrixImage.reindex M.identify M.identify_apply (aut M.K Q.X M.J M.degree M.kind sj)
  have m := M.matched N common
  have a : SameImage (additive M.rep) (action S) := by rw [M.forget]; exact m
  have result := specified (p := p) a h α
  rw [M.forget] at result
  exact result

end QIso.Supplement
