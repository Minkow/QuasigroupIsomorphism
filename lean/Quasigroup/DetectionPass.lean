import Quasigroup.ModuleSection

/-! A group-algebra operator acts on each invariant subquotient. We use
only additive operations and composition, with no chosen invariant complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {R : Section G X M} {f g : End X}

def Pass (R : Section G X M) (f : End X) : Prop :=
  ∃ t : End M, ∀ x y, R.rel x y → R.rel (f x) (t y)

namespace Pass

theorem zero (R : Section G X M) : Pass R 0 := ⟨0,fun _ _ _ => R.zero⟩

theorem one (R : Section G X M) : Pass R 1 := ⟨1,fun _ _ r => r⟩

theorem action (R : Section G X M) (s : G) :
    Pass R (DistribMulAction.toAddMonoidHom X s) :=
  ⟨DistribMulAction.toAddMonoidHom M s,fun _ _ h => R.equiv s h⟩

theorem add (h : Pass R f) (k : Pass R g) : Pass R (f+g) :=
  ⟨h.choose+k.choose,fun x y z => R.add (h.choose_spec x y z) (k.choose_spec x y z)⟩

theorem sub (h : Pass R f) (k : Pass R g) : Pass R (f-g) :=
  ⟨h.choose-k.choose,fun x y z => R.sub (h.choose_spec x y z) (k.choose_spec x y z)⟩

theorem mul (h : Pass R f) (k : Pass R g) : Pass R (f*g) :=
  ⟨h.choose*k.choose,fun x y z => h.choose_spec _ _ (k.choose_spec x y z)⟩

def down (h : Pass R f) : End M := h.choose

theorem descends (h : Pass R f) {x : X} {y : M} (m : R.rel x y) :
    R.rel (f x) (h.down y) := h.choose_spec x y m

theorem down_add (h : Pass R f) (k : Pass R g) :
    (h.add k).down = h.down + k.down := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,m⟩ := R.onto y
  exact R.unique ((h.add k).descends m) (R.add (h.descends m) (k.descends m))

theorem preserves (h : Pass R f) {x : X} (m : x ∈ R.kernel) : f x ∈ R.kernel := by
  have l := h.descends (show R.rel x 0 from m)
  rw [map_zero] at l
  exact l

end Pass

end QIso.Detection
