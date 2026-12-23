import Quasigroup.RowCount
import Quasigroup.RowOffsets
import Quasigroup.CyclicCounts

/-! Count each point once. Working on the original position set
avoids multiplying counts by stabilizer orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

open Finset
variable [DecidableEq Z] [Fintype X]

def string [DecidableEq R] (f : X → Z) (i : Row A X R) (j : R) (z : Z) : ℤ :=
  ∑ x, if name A x = i.pos then
    if i.value x = j then if f x = z then 1 else 0 else 0 else 0

namespace Normalizer
variable (d : Normalizer G A X)

omit [Fintype X] in
theorem same_orbit (g : G) (i : Row A X R) (x : X) :
    name A (g • x) = (d.send g i).pos ↔ name A x = i.pos := by
  rw [←d.map_name]
  change d.move g (name A x) = d.move g i.pos ↔ _
  refine ⟨fun h => ?_,congrArg (d.move g)⟩
  have t := congrArg (d.move g⁻¹) h
  rwa [d.moves,d.moves,inv_mul_cancel,d.zero,d.zero] at t

theorem transport [DecidableEq R] (g : G) (i : Row A X R) (f : X → Z) (j : R) :
    string f (d.send g i) (j + d.offset g i) = string (fun x => f (g • x)) i j := by
  funext z
  symm
  unfold string
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro x
  simp only [MulAction.toPerm_apply,d.same_orbit]
  by_cases m : name A x = i.pos
  · simp only [if_pos m,d.carry _ _ m,add_left_inj]
  rw [if_neg m,if_neg m]

end Normalizer
namespace Row
variable (p : Names A X)

def word (φ : (A ⧸ Stab p) →+ R) : Row A X R := ((factors p R).symm φ).val

def point (a : A ⧸ Stab p) : X := ((orbit_equiv p).symm a).val

omit [Fintype X] in
theorem point_rule (a : A) : point p (QuotientAddGroup.mk' (Stab p) a) = a +ᵥ origin p :=
  AddAction.orbitEquivQuotientStabilizer_symm_apply A (origin p) a

omit [Fintype X] in
theorem value_point (φ : (A ⧸ Stab p) →+ R) (a : A ⧸ Stab p) :
    (word p φ).value (point p a) = φ a := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (Stab p) a
  rw [point_rule]
  exact (word p φ).argument t

omit [Fintype X] in
theorem point_in (x : X) (h : name A x = p) : ∃ a, point p a = x :=
  ⟨orbit_equiv p ⟨x,h⟩,congrArg Subtype.val ((orbit_equiv p).symm_apply_apply _)⟩

theorem reads [Fintype (A ⧸ Stab p)] (f : X → Z) (φ : (A ⧸ Stab p) →+ ZMod n)
    (j : ZMod n) (z : Z) :
    string f (word p φ) j z = counts (fun a => if f (point p a) = z then 1 else 0) φ j := by
  let f' := fun x => if (word p φ).value x = j then if f x = z then (1:ℤ) else 0 else 0
  change (∑ x, if name A x = p then f' x else 0) = _
  rw [←sum_filter,sum_subtype _ (p := fun x => name A x = p) (fun _ => by simp),counts]
  symm
  apply Fintype.sum_equiv (orbit_equiv p).symm
  intro a
  change _ = f' (point p a)
  simp only [f',value_point]

end Row
end QIso.Shifts
