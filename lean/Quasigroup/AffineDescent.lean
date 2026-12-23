import Quasigroup.AffineProgram

/-! Affine descent along a surjection with simultaneous reduction
of the coefficient group. The action on the quotient and the induced
cocycle are both proved independent of all lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {P : Patch G M} {π : G →* B} {D : AddSubgroup M}

def fromFunction (c : G → M) (law : ∀ x y, c (x*y) = c x + x • c y) : Patch G M where
  legal x v := c x = v
  unique x := ⟨c x,rfl,fun _ h => h.symm⟩
  combine x y _ _ hx hy := by rw [law,hx,hy]

theorem fromFunction_value (c : G → M) (law : ∀ x y, c (x*y) = c x + x • c y) (x : G) :
    (fromFunction c law).error x = c x :=
  ((fromFunction c law).legal_iff _ _).mp rfl

def Solution (P : Patch G M) (w : M) := {r : Reply G // r.Correct (fun x => P.error x = w)}

structure Reduction (P : Patch G M) (π : G →* B) (D : AddSubgroup M) : Prop where
  onto : Function.Surjective π
  stable : InvariantUnder G D
  trivial : ∀ x ∈ π.ker, ∀ v : M, x • v - v ∈ D
  lands : ∀ x ∈ π.ker, P.error x ∈ D

theorem same_lift {g h : G} (e : π g = π h) : g*h⁻¹ ∈ π.ker :=
  MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,mul_inv_cancel])

namespace Reduction
variable (T : P.Reduction π D)

def raise (b : B) := (T.onto b).choose
theorem lifts (b : B) : π (T.raise b) = b := (T.onto b).choose_spec

def move (b : B) : M ⧸ D →+ M ⧸ D :=
  QuotientAddGroup.map D D (DistribMulAction.toAddMonoidHom M (T.raise b))
    (fun _ h => T.stable _ _ h)

theorem project (g : G) (v : M) :
    T.move (π g) ((QuotientAddGroup.mk' D) v) = (QuotientAddGroup.mk' D) (g • v) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change T.raise (π g) • v - g • v ∈ D
  have k := T.trivial _ (same_lift (T.lifts (π g))) (g • v)
  rwa [mul_smul,inv_smul_smul] at k

def act : DistribMulAction B (M ⧸ D) where
  smul b v := T.move b v
  smul_add b _ _ := map_add (T.move b) _ _
  smul_zero b := map_zero (T.move b)
  one_smul v := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D v
    change T.move 1 _ = _
    rw [← map_one π,T.project,one_smul]
  mul_smul a b v := by
    obtain ⟨g,rfl⟩ := T.onto a
    obtain ⟨h,rfl⟩ := T.onto b
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D v
    change T.move _ _ = T.move _ (T.move _ _)
    rw [← map_mul,T.project,T.project,T.project,mul_smul]

def value (b : B) : M ⧸ D := (QuotientAddGroup.mk' D) (P.error (T.raise b))

theorem at_lift (g : G) :
    T.value (π g) = (QuotientAddGroup.mk' D) (P.error g) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have h := T.lands _ (same_lift (T.lifts (π g)))
  have k := T.trivial _ (same_lift (T.lifts (π g))) (P.error g)
  rw [mul_smul] at k
  rw [P.cocycle,P.inverse,smul_neg,← sub_eq_add_neg] at h
  simpa only [sub_add_sub_cancel] using D.add_mem h k

theorem law (a b : B) : T.value (a*b) = T.value a + T.move a (T.value b) := by
  obtain ⟨g,rfl⟩ := T.onto a
  obtain ⟨h,rfl⟩ := T.onto b
  rw [← map_mul,T.at_lift,T.at_lift,T.at_lift,T.project,P.cocycle,map_add]

def descend : letI := T.act; Patch B (M ⧸ D) :=
  letI := T.act
  fromFunction T.value T.law

theorem down (g : G) : letI := T.act
    T.descend.error (π g) = (QuotientAddGroup.mk' D) (P.error g) :=
  letI := T.act
  (fromFunction_value T.value T.law _).trans (T.at_lift _)

abbrev Output (w : M) := letI := T.act; T.descend.Solution ((QuotientAddGroup.mk' D) w)

theorem answers {w : M} (a : T.Output w) (g : G) :
    a.val.denotes (π g) ↔ P.error g - w ∈ D := by
  letI := T.act
  rw [← a.property]
  dsimp only
  rw [T.down]
  exact QuotientAddGroup.eq_iff_sub_mem

end Reduction
end QIso.Gluing.Patch
