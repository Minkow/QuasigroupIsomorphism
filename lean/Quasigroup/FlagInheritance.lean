import Quasigroup.FlagFactors

/-! The same orbit bounds and the same number of queries work on
a subquotient and on every restriction to a subgroup. -/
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

namespace Section
variable (R : Section G X Y) {D E : AddSubgroup X} {b n : ℕ}

def liftIn (E : AddSubgroup X) (y : Y) : X :=
  if h : ∃ x ∈ E, R.rel x y then h.choose else 0

theorem liftIn_ok {y : Y} (h : y ∈ R.image E) :
    R.liftIn E y ∈ E ∧ R.rel (R.liftIn E y) y := by
  change ∃ x ∈ E, R.rel x y at h
  rw [liftIn,dif_pos h]
  exact h.choose_spec

theorem inherits (h : Bound D E b) : Bound (R.image D) (R.image E) b := by
  obtain ⟨f,t⟩ := h
  refine ⟨f ∘ R.liftIn E,?_⟩
  intro y hy z hz e
  obtain ⟨a,k⟩ := R.liftIn_ok hy
  obtain ⟨c,l⟩ := R.liftIn_ok hz
  exact ⟨_,t _ a _ c e,R.sub k l⟩

theorem stages (s : Stages G b D E n) : Stages G b (R.image D) (R.image E) n := by
  induction s with
  | same => exact .same
  | extend h le bound _ ih =>
    exact .extend (R.image_stable h) (R.image_mono le) (R.inherits bound) ih

include R in
theorem flag (s : Stages G b (⊥ : AddSubgroup X) ⊤ n) :
    Stages G b (⊥ : AddSubgroup Y) ⊤ n := by
  have t := R.stages s
  rwa [R.image_bot,R.image_top] at t

def restrict (H : Subgroup G) : Section H X Y where
  rel := R.rel
  zero := R.zero
  sub := R.sub
  equiv g := R.equiv g.val
  unique := R.unique
  onto := R.onto

theorem stages_subgroup (H : Subgroup G) (s : Stages G b D E n) :
    Stages H b D E n := by
  induction s with
  | same => exact .same
  | extend h le bound _ ih => exact .extend (fun g => h g.val) le bound ih

def program (H : Subgroup G) (s : Stages G b (⊥ : AddSubgroup X) ⊤ n)
    (P : Patch H Y) (w : Y) : P.Program w n b :=
  P.program w (stages_subgroup H (R.flag s))

theorem oneLayer (G : Type u) [Group G] [DistribMulAction G X] [Finite X]
    (h : Nat.card X ≤ b) : Stages G b (⊥ : AddSubgroup X) ⊤ 1 := by
  refine .extend Patch.first bot_le (encode id h ?_) .same
  intro x _ y _ e
  exact AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr e)

include R in
theorem small [Finite X] (h : Nat.card X ≤ b) :
    Stages G b (⊥ : AddSubgroup Y) ⊤ 1 := R.flag (oneLayer G h)

end Section
end QIso.Tensor
