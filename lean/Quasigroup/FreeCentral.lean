import Quasigroup.CycleIdentity
import Mathlib.RingTheory.IntegralDomain

/-! Fixed-point-free abelian groups are cyclic. In the finite ring
they generate, distinct group elements have invertible difference. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

def FreeOn (ρ : Rep G M) (H : Subgroup G) :=
  ∀ g ∈ H, g ≠ 1 → ∀ x : M, act ρ g x = x → x = 0

theorem FreeOn.equal (h : FreeOn ρ H) {x y : H} (ne : x ≠ y) {v : M}
    (a : act ρ x.val v = act ρ y.val v) : v = 0 := by
  have f : y.val⁻¹*x.val ≠ 1 := fun e => ne (Subtype.ext (inv_mul_eq_one.mp e).symm)
  apply h _ (H.mul_mem (H.inv_mem y.property) x.property) f
  rw [map_mul,AddMonoid.End.coe_mul,Function.comp_apply,a]
  change (act ρ y.val⁻¹ * act ρ y.val) v = _
  rw [←map_mul,inv_mul_cancel,map_one]
  rfl

theorem FreeOn.inject (h : FreeOn ρ H) {x y : H} (ne : x ≠ y) :
    Function.Injective (act ρ x.val - act ρ y.val) := by
  intro v w e
  apply sub_eq_zero.mp
  apply h.equal ne
  apply sub_eq_zero.mp
  change (act ρ x.val - act ρ y.val) (v-w) = 0
  rw [map_sub,e,sub_self]

variable {R : Type w} [CommRing R] [Nontrivial R] [Finite G]

theorem unit_separation (f : G →* R) (apart : ∀ x y, x ≠ y → IsUnit (f x - f y)) :
    IsCyclic G := by
  obtain ⟨L,m⟩ := Ideal.exists_maximal R
  letI := m
  letI := Ideal.Quotient.field L
  let q := Ideal.Quotient.mk L
  let j := q.toMonoidHom.comp f
  apply isCyclic_of_subgroup_isDomain j
  intro x y e
  have eq : q (f x) = q (f y) := e
  by_contra ne
  exact ((apart x y ne).map q).ne_zero (by rw [map_sub,eq,sub_self])

variable [Finite M] [Nontrivial M]

theorem FreeOn.cyclic (h : FreeOn ρ H) (ab : ∀ x y : H, x*y = y*x) : IsCyclic H := by
  let a := (act ρ).comp H.subtype
  let D := Subring.closure (Set.range a)
  have comm : ∀ x ∈ Set.range a, ∀ y ∈ Set.range a, x*y = y*x := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [←map_mul,ab, map_mul]
  letI : CommRing D := Subring.closureCommRingOfComm comm
  let f : H →* D := a.codRestrict D (fun x => Subring.subset_closure ⟨x,rfl⟩)
  haveI : Finite (AddMonoid.End M) :=
    Finite.of_injective (fun f : AddMonoid.End M => ⇑f) DFunLike.coe_injective
  haveI : Nontrivial D := by
    obtain ⟨v,hv⟩ := exists_ne (0 : M)
    exact ⟨1,0,fun e => hv (congrArg (fun x : D => x.val v) e)⟩
  refine unit_separation f ?_
  intro x y ne
  rw [IsUnit.isUnit_iff_mulLeft_bijective,← Finite.injective_iff_bijective]
  intro r s e
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro t
  exact h.inject ne (congrArg (fun u : D => u.val t) e)

end QIso.Soluble.Linear
