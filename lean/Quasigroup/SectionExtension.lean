import Quasigroup.ChangeSection

/-! Two-stage lifting of a potential works for arbitrary
extensions, including extensions that do not split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

namespace AllSections

variable {D : AddSubgroup V} (h : InvariantUnder G D) (P : Patch G V)

theorem solve_inside (inside : ∀ g, P.error g ∈ D)
    (good : letI := Section.subAction h; HOneZero G D) :
    ∃ z ∈ D, ∀ g : G, P.error g = g • z - z := by
  letI := Section.subAction h
  let f (g : G) : D := ⟨P.error g,inside g⟩
  have e (a b : G) : f (a*b) = f a + a • f b := Subtype.ext (P.cocycle a b)
  obtain ⟨x,ex⟩ := good (fromFunction f e)
  refine ⟨x.val,x.property,fun g => ?_⟩
  have t := ex g
  rw [fromFunction_value] at t
  exact congrArg Subtype.val t

theorem solve_in (inside : ∀ g, P.error g ∈ D)
    (good : letI := Section.subAction h; HOneZero G D) : P.Principal := by
  obtain ⟨z,_,hz⟩ := solve_inside h P inside good
  exact ⟨z,hz⟩

theorem solve_step
    (lo : letI := Section.subAction h; HOneZero G D)
    (hi : letI := (P.bySpace h).act; (P.bySpace h).descend.Principal) : P.Principal := by
  let T := P.bySpace h
  letI := T.act
  let π := QuotientAddGroup.mk' D
  obtain ⟨y,hy⟩ := hi
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective D y
  apply P.combine_origins (z := z)
  refine solve_in h _ ?_ lo
  intro g
  have a : T.descend.error g = π (P.error g) := T.down g
  have b : g • π z = π (g • z) := T.project g z
  have c : T.descend.error g = g • π z - π z := hy g
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change π _ = 0
  rw [changed,map_sub,map_sub,←a,c,b,sub_self]

omit [Fact p.Prime] in
theorem extension {Z : Type*} [AddCommGroup Z] [DistribMulAction G Z]
    (L : Pair G V Z W) (lo : AllSections.{u,v,d} p G V) (hi : AllSections.{u,w,d} p G W) :
    AllSections.{u,_,d} p G Z := by
  intro M _ _ _ _ R P
  let D := L.step R
  letI : Module (ZMod p) D := AddCommGroup.zmodModule (by
    intro x
    apply Subtype.ext
    change p • x.val = (0 : M)
    rw [←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul])
  letI : Module (ZMod p) (M ⧸ D) := AddCommGroup.zmodModule (by
    intro w
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective D w
    rw [←map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero])
  apply solve_step (L.stable R) P
  · letI := Section.subAction (L.stable R)
    exact lo (L.lower R)
  letI := (P.bySpace (L.stable R)).act
  exact hi (L.upper R P) _

end AllSections
end QIso.BlockTest
