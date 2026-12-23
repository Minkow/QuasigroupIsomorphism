import Quasigroup.JointStableGroup
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.FieldTheory.Finite.Basic

/-! For an irreducible normal image the full endomorphism algebra is a finite field. The subalgebra itself needs no choice of coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

def commutesWith (R : Subgroup Q.Marginal) (f : Lin (ZMod p) Q.X) :=
  ∀ (g : R) x, f (g.val.val x) = g.val.val (f x)

theorem additive_scalar (e : AddAut Q.X) (c : ZMod p) (x : Q.X) : e (c • x) = c • e x :=
  map_smul (e.toAddMonoidHom.toZModLinearMap p) c x

def commuting (R : Subgroup Q.Marginal) : Subalgebra (ZMod p) (Lin (ZMod p) Q.X) where
  carrier := {f | commutesWith R f}
  zero_mem' g _ := (map_zero g.val.val).symm
  add_mem' {f h} a b g x := by
    change f _ + h _ = g.val.val (f x + h x)
    rw [map_add,a g,b g]
  one_mem' _ _ := rfl
  mul_mem' {f h} a b g x := by
    change f (h _) = g.val.val (f (h x))
    rw [b g,a g]
  algebraMap_mem' c g x := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (additive_scalar g.val.val c x).symm

namespace commuting
variable (irr : ¬ Reducible (Q.preimage R) p Q.X)

include irr in
theorem zero_of_kills (f : commuting R) {x : Q.X} (nz : x ≠ 0) (eq : f.val x = 0) :
    f = 0 := by
  let W := LinearMap.ker f.val
  have st : Stable (Q.preimage R) W := by
    intro g z m
    apply LinearMap.mem_ker.mpr
    have t := f.property ⟨Q.singleMap g.val,g.property⟩ z
    exact t.trans ((congrArg _ (LinearMap.mem_ker.mp m)).trans (map_zero _))
  have lo : W ≠ ⊥ := by
    intro e
    exact nz (show x ∈ (⊥ : Submodule (ZMod p) Q.X) from e ▸
      (show x ∈ W from LinearMap.mem_ker.mpr eq))
  have hi : W = ⊤ := Classical.byContradiction fun h => irr ⟨W,st,lo,h⟩
  exact Subtype.ext (LinearMap.ext fun z => LinearMap.mem_ker.mp
    (show z ∈ W from by rw [hi]; trivial))

include irr in
theorem regular : NoZeroDivisors (commuting R) := by
  constructor
  intro f g h
  refine or_iff_not_imp_left.mpr fun n => ?_
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  by_contra neq
  exact n (zero_of_kills irr f (x := g.val x) neq
    (DFunLike.congr_fun (congrArg Subtype.val h) x))

instance finite (R : Subgroup Q.Marginal) : Finite (commuting R) :=
  Finite.of_injective (fun f : commuting R => fun x => f.val x)
    (fun _ _ e => Subtype.ext (LinearMap.ext (congrFun e)))

include irr in
theorem size (pos : 0 < Q.a) : Nat.card (commuting R) ≤ p^Q.a := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨x,hx⟩ := exists_ne (0 : Q.X)
  have inj : Function.Injective (fun f : commuting R => f.val x) := by
    intro f g h
    exact sub_eq_zero.mp (zero_of_kills irr (f-g) hx (sub_eq_zero.mpr h))
  have h := Nat.card_le_card_of_injective _ inj
  rwa [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q.X),show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at h

def field (pos : 0 < Q.a) (irr : ¬ Reducible (Q.preimage R) p Q.X) : Field (commuting R) := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  letI : Fintype (commuting R) := Fintype.ofFinite _
  letI := regular irr
  letI : IsDomain (commuting R) := NoZeroDivisors.to_isDomain _
  letI := Fintype.divisionRingOfIsDomain (commuting R)
  exact littleWedderburn _

end commuting

end QIso.Tensor.Problem
