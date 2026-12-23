import Quasigroup.AffineSplit
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free

/-! A subquotient of a prime-field representation given by the graph
of the quotient map on its domain. The graph need not be defined on
the whole space. Only surjectivity onto the output is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor
open Gluing
universe u v w t r s
variable {G : Type u} [Group G]
  {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
  {Z : Type t} [AddCommGroup Z] [DistribMulAction G Z]
  {W : Type r} [AddCommGroup W] [DistribMulAction G W]

structure Section (G : Type u) [Group G] (X : Type v) [AddCommGroup X] [DistribMulAction G X]
    (Y : Type w) [AddCommGroup Y] [DistribMulAction G Y] where
  rel : X → Y → Prop
  zero : rel 0 0
  sub : ∀ {x y a b}, rel x y → rel a b → rel (x-a) (y-b)
  equiv : ∀ g : G, ∀ {x y}, rel x y → rel (g • x) (g • y)
  unique : ∀ {x y z}, rel x y → rel x z → y = z
  onto : ∀ y, ∃ x, rel x y

namespace Section
variable (R : Section G X Y)

theorem neg {x : X} {y : Y} (h : R.rel x y) : R.rel (-x) (-y) := by
  simpa using R.sub R.zero h

theorem add {x a : X} {y b : Y} (h : R.rel x y) (k : R.rel a b) :
    R.rel (x+a) (y+b) := by simpa using R.sub h (R.neg k)

theorem nsmul {x : X} {y : Y} (h : R.rel x y) (n : ℕ) :
    R.rel (n • x) (n • y) := by
  induction n with
  | zero => simpa using R.zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact R.add ih h

theorem scalar {p : ℕ} [NeZero p] [Module (ZMod p) X] [Module (ZMod p) Y]
    {x : X} {y : Y} (h : R.rel x y) (a : ZMod p) :
    R.rel (a • x) (a • y) := by
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using R.nsmul h a.val

def domain : AddSubgroup X where
  carrier := {x | ∃ y, R.rel x y}
  zero_mem' := ⟨_,R.zero⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,R.add h k⟩
  neg_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,R.neg h⟩

def kernel : AddSubgroup X where
  carrier := {x | R.rel x 0}
  zero_mem' := R.zero
  add_mem' := fun h k => by simpa using R.add h k
  neg_mem' := fun h => by simpa using R.neg h

theorem in_domain : R.kernel ≤ R.domain := fun _ h => ⟨_,h⟩

theorem domain_stable : InvariantUnder G R.domain := by
  rintro g _ ⟨y,h⟩
  exact ⟨_,R.equiv g h⟩

theorem kernel_stable : InvariantUnder G R.kernel := by
  intro g x h
  change R.rel (g • x) 0
  simpa only [smul_zero] using R.equiv g (show R.rel x 0 from h)

theorem congruent {x a : X} {y b : Y} (h : R.rel x y) (k : R.rel a b) :
    x-a ∈ R.kernel ↔ y = b := by
  constructor
  · intro t
    exact sub_eq_zero.mp (R.unique (R.sub h k) t)
  intro t
  change R.rel (x-a) 0
  simpa only [t,sub_self] using R.sub h k

def read (x : R.domain) := (show ∃ y, R.rel x.val y from x.property).choose

theorem graph (x : R.domain) : R.rel x.val (R.read x) :=
  (show ∃ y, R.rel x.val y from x.property).choose_spec

def proj : R.domain →+ Y :=
  AddMonoidHom.mk' R.read (fun x y => R.unique (R.graph _) (R.add (R.graph x) (R.graph y)))

theorem projects {x : R.domain} {y : Y} : R.proj x = y ↔ R.rel x.val y :=
  ⟨fun h => h ▸ R.graph x, fun h => R.unique (R.graph _) h⟩

theorem surjective : Function.Surjective R.proj := by
  intro y
  obtain ⟨x,h⟩ := R.onto y
  exact ⟨⟨x,_,h⟩,R.projects.mpr h⟩

include R in
theorem size [Finite X] : Nat.card Y ≤ Nat.card X :=
  (Nat.card_le_card_of_surjective _ R.surjective).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

def same (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] :
    Section G X X where
  rel := Eq
  zero := rfl
  sub h k := congrArg₂ (· - ·) h k
  equiv g _ _ h := congrArg (g • ·) h
  unique h k := h.symm.trans k
  onto y := ⟨y,rfl⟩

def trans (S : Section G Y Z) : Section G X Z where
  rel x z := ∃ y, R.rel x y ∧ S.rel y z
  zero := ⟨_,R.zero,S.zero⟩
  sub := by rintro _ _ _ _ ⟨_,h,k⟩ ⟨_,a,b⟩; exact ⟨_,R.sub h a,S.sub k b⟩
  equiv := by rintro g _ _ ⟨_,h,k⟩; exact ⟨_,R.equiv g h,S.equiv g k⟩
  unique := by
    rintro _ _ _ ⟨_,h,k⟩ ⟨_,a,b⟩
    obtain rfl := R.unique h a
    exact S.unique k b
  onto z := by
    obtain ⟨y,k⟩ := S.onto z
    obtain ⟨x,h⟩ := R.onto y
    exact ⟨x,y,h,k⟩

end Section
end QIso.Tensor
