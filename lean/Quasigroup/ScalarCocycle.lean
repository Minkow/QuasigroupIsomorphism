import Quasigroup.FixedFunctional
import Quasigroup.AffineSplit

/-! A scalar criterion for a cocycle to land in an invariant
subspace. A nonzero projected cocycle on a p-group is detected
by a scalar additive character on the group itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

variable [vec : Module (ZMod p) V]

def values (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :=
  Submodule.span (ZMod p) (Set.range P.error)

theorem value_mem (g : G) : P.error g ∈ P.values p :=
  Submodule.subset_span (Set.mem_range_self _)

theorem values_stable : InvariantUnder G (P.values p).toAddSubgroup := by
  intro a x hx
  change a • x ∈ P.values p
  let f := (DistribMulAction.toAddMonoidHom V a).toZModLinearMap p
  suffices P.values p ≤ (P.values p).comap f from this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  change a • P.error g ∈ P.values p
  have t := (P.values p).sub_mem (P.value_mem (a*g)) (P.value_mem a)
  rwa [P.cocycle,add_sub_cancel_left] at t

variable [Finite V]
include vec

theorem scalar (hp : IsPGroup p G) (ne : ∃ g, P.error g ≠ 0) :
    ∃ f : V →+ ZMod p,
      (∀ a b : G, f (P.error (a*b)) = f (P.error a) + f (P.error b)) ∧
      ∃ g, f (P.error g) ≠ 0 := by
  have h : P.values p ≠ ⊥ := by
    obtain ⟨g,e⟩ := ne
    exact (Submodule.ne_bot_iff _).mpr ⟨_,P.value_mem g,e⟩
  obtain ⟨f,inv,t⟩ := functional P.values_stable hp h
  refine ⟨f.toAddMonoidHom,?_,?_⟩
  · intro a b
    change f _ = f _ + f _
    rw [P.cocycle,map_add,inv _ _ (P.value_mem b)]
  by_contra! z
  exact t (Submodule.span_le.mpr (by
    rintro _ ⟨g,rfl⟩
    exact LinearMap.mem_ker.mpr (z g)))

theorem supported {W : AddSubgroup V} (hp : IsPGroup p G) (stable : InvariantUnder G W)
    (no : ∀ f : V →+ ZMod p, W ≤ f.ker →
      (∀ a b : G, f (P.error (a*b)) = f (P.error a)+f (P.error b)) →
      ∀ g, f (P.error g) = 0) (g : G) : P.error g ∈ W := by
  let T := P.bySpace stable
  letI := T.act
  let π := QuotientAddGroup.mk' W
  have val (x : G) : T.descend.error x = π (P.error x) := T.down x
  by_contra ne
  have nonzero : ∃ h, T.descend.error h ≠ 0 :=
    ⟨g,by rw [val]; exact fun e => ne ((QuotientAddGroup.eq_zero_iff _).mp e)⟩
  letI : Module (ZMod p) (V ⧸ W) := AddCommGroup.zmodModule (by
    intro w
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective W w
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero])
  obtain ⟨f,law,a,ha⟩ := T.descend.scalar hp nonzero
  refine ha ?_
  rw [val]
  apply no (f.comp π)
  · intro v hv
    change f (π v) = 0
    rw [(show π v = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hv),map_zero]
  intro x y
  simpa only [val,AddMonoidHom.comp_apply] using law x y

end QIso.Gluing.Patch
