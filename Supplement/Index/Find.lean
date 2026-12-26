import Supplement.Index.Support
import Supplement.Primitive.Coatom

/-!
# A moving class-two subgroup supplies a supported character

Maximal subgroups are normal by the central commutator condition.
The quotient by a maximal subgroup is a permissible target for the
character count. No assumption on the exponent is necessary.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]

def Two (G : Type u) [Group G] := ∀ g h : G, ⁅g,h⁆ ∈ center G

theorem Two.normal (h : Two G) {P : Subgroup G} (m : IsCoatom P) : P.Normal := by
  rcases (le_normalizer : P ≤ P.normalizer).eq_or_lt with e|e
  · have c : center G ≤ P := center_le_normalizer.trans e.ge
    constructor
    intro x t g
    have k := P.mul_mem (c (h g x)) t
    rwa [commutatorElement_def,inv_mul_cancel_right] at k
  exact normalizer_eq_top_iff.mp (m.2 _ e)

theorem line {P : Subgroup G} [P.Normal] (m : IsCoatom P) : PrimeLine (G ⧸ P) := by
  intro a n
  let π := QuotientGroup.mk' P
  have l : P < (zpowers a).comap π := by
    have h : π.ker = P := QuotientGroup.ker_mk' P
    constructor
    · intro g t
      change π g ∈ zpowers a
      rw [MonoidHom.mem_ker.mp (h.ge t)]
      exact one_mem _
    · intro b
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective P a
      exact n (h.ge (b (mem_zpowers (π u))))
  have f : zpowers a = ⊤ := (comap_injective (QuotientGroup.mk'_surjective P))
    ((m.2 _ l).trans (comap_top π).symm)
  exact fun z => f.ge (mem_top z)

theorem find [Finite G] (h : Two G) (x : X) (s : stabilizer G x ≠ ⊤) :
    ∃ (Z : Type u) (_ : CommGroup Z) (_ : Finite Z), PrimeLine Z ∧
      ∃ χ : Support G X Z, χ.val ≠ 1 := by
  obtain ⟨P,l,m⟩ := Primitive.maximal _ s
  letI := h.normal m
  have p := line m
  let π := QuotientGroup.mk' P
  have e : π ≠ 1 := fun t => m.ne_top (P.eq_top_iff'.mpr fun g =>
    (QuotientGroup.eq_one_iff g).mp (DFunLike.congr_fun t g))
  have v : ∃ g, π g ≠ 1 := by
    by_contra! k
    exact e (MonoidHom.ext k)
  obtain ⟨g,a⟩ := v
  letI : IsCyclic (G ⧸ P) := ⟨π g,p _ a⟩
  letI := IsCyclic.commGroup (α := G ⧸ P)
  refine ⟨G ⧸ P,inferInstance,inferInstance,p,⟨π,x,?_⟩,e⟩
  rwa [QuotientGroup.ker_mk']

end QIso.Supplement.Index
