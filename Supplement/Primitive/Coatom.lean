import Supplement.Primitive.Inner
import Supplement.Primitive.Local

/-!
# A primitive component of controlled degree

For a proper, nontrivial projection U choose a maximal overgroup
of its stabilizer in the local group. Every coset has an inner
representative, so the new degree is at most the index of U.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}

def preserves (J : Subgroup (MulAut T)) (U : Subgroup T) : Subgroup J where
  carrier := {e | ∀ t : T, t ∈ U ↔ e.val t ∈ U}
  one_mem' := fun _ => Iff.rfl
  mul_mem' {a b} u v t := (v t).trans (u (b.val t))
  inv_mem' {a} u t := by
    have p := u (a.val⁻¹ t)
    rw [MulAut.apply_inv_self] at p
    exact p.symm

theorem maximal [Finite G] (U : Subgroup G) (h : U ≠ ⊤) :
    ∃ B : Subgroup G, U ≤ B ∧ IsCoatom B := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let S := {K : Subgroup G | U ≤ K ∧ K ≠ ⊤}
  obtain ⟨B,⟨v,p⟩,w⟩ := (Set.toFinite S).exists_maximal ⟨U,le_rfl,h⟩
  refine ⟨B,v,p,fun A lt => ?_⟩
  exact by_contra fun ne => lt.not_ge (w ⟨v.trans lt.le,ne⟩ lt.le)

theorem coset_limit [Finite T] {B : Subgroup G} {U : Subgroup T} (f : T →* G)
    (sub : U ≤ B.comap f) (p : ∀ a : G, ∃ t : T, ∃ b ∈ B, a = f t * b) :
    B.index ≤ U.index := by
  let d : T ⧸ U → G ⧸ B := Quotient.lift (s := QuotientGroup.leftRel U)
    (fun t => QuotientGroup.mk (f t)) (by
      intro a b e
      apply QuotientGroup.eq.mpr
      rw [←map_inv,←map_mul]
      exact sub (QuotientGroup.leftRel_apply.mp e))
  rw [B.index_eq_card,U.index_eq_card]
  apply Nat.card_le_card_of_surjective d
  intro c
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨t,b,h,rfl⟩ := p a
  exact ⟨QuotientGroup.mk t,(QuotientGroup.mk_mul_of_mem _ h).symm⟩

variable {J : Subgroup (MulAut T)} {U : Subgroup T}

theorem proper [IsSimpleGroup T] (h : ContainsInner J) (l : U ≠ ⊥) (k : U ≠ ⊤) :
    preserves J U ≠ ⊤ := by
  intro e
  have normal : U.Normal := by
    constructor
    intro a m b
    have v : inside h b ∈ preserves J U := e.ge (mem_top _)
    exact (v a).mp m
  exact k (normal.eq_bot_or_eq_top.resolve_left l)

theorem contains (h : ContainsInner J) : U ≤ (preserves J U).comap (inside h) := by
  intro a m
  exact mem_normalizer_iff.mp (le_normalizer m)

namespace Rows
variable (D : Rows q x)

theorem local_preserves (i : Fin D.r) (g : D.shuffle.ker) (v : g.val • x = x) :
    (D.act i).rangeRestrict g ∈ preserves (D.act i).range (viewed q x) := by
  intro a
  refine ⟨D.local_stable i g v,fun t => ?_⟩
  have s : (g⁻¹).val • x = x := inv_smul_eq_iff.mpr v.symm
  have m := D.local_stable i g⁻¹ s (u := D.act i g a) t
  rwa [map_inv,MulAut.inv_apply_self] at m

variable [IsPretransitive M X]

theorem local_decompose (i : Fin D.r) (e : (D.act i).range) :
    ∃ t : T, ∃ b ∈ preserves (D.act i).range (viewed q x), e = inside (D.inner_mem i) t * b := by
  obtain ⟨g,w⟩ := e.property
  obtain ⟨a,p,z,t⟩ := representative (M := M) x g.val
  have h : p ∈ D.shuffle.ker := (D.shuffle.ker.mul_mem_cancel_left
    (D.kernel_contains a.property)).mp (t ▸ g.property)
  let b : D.shuffle.ker := ⟨p,h⟩
  refine ⟨D.f i a,_,D.local_preserves i b z,Subtype.ext ?_⟩
  rw [←w,show g = Subgroup.inclusion D.kernel_contains a * b from Subtype.ext t,
    map_mul,D.inner_action]
  rfl

end Rows

end QIso.Supplement.Primitive
