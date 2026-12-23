import Quasigroup.FlagInheritance

/-! Transfer a flag on a section back to the interval between
its kernel and domain, with the same per-step capacity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor.Section
open Gluing
universe u v w
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    (S : Section G X Y) {D E : AddSubgroup Y} {b n : ℕ}

def back (D : AddSubgroup Y) : AddSubgroup X where
  carrier := {x | ∃ y ∈ D, S.rel x y}
  zero_mem' := ⟨_,D.zero_mem,S.zero⟩
  neg_mem' := by rintro _ ⟨_,m,h⟩; exact ⟨_,D.neg_mem m,S.neg h⟩
  add_mem' := by rintro _ _ ⟨_,m,h⟩ ⟨_,n,k⟩; exact ⟨_,D.add_mem m n,S.add h k⟩

theorem back_mono (le : D ≤ E) : S.back D ≤ S.back E := by
  rintro _ ⟨_,m,h⟩
  exact ⟨_,le m,h⟩

theorem back_stable (d : InvariantUnder G D) : InvariantUnder G (S.back D) := by
  rintro g _ ⟨y,m,h⟩
  exact ⟨_,d g _ m,S.equiv g h⟩

theorem back_bot : S.back ⊥ = S.kernel := by
  ext x
  constructor
  · rintro ⟨y,m,h⟩
    rw [AddSubgroup.mem_bot] at m
    subst y; exact h
  exact fun h => ⟨0,AddSubgroup.zero_mem _,h⟩

theorem back_top : S.back ⊤ = S.domain := by
  ext x
  exact ⟨fun ⟨y,_,t⟩ => ⟨_,t⟩,fun ⟨y,t⟩ => ⟨y,AddSubgroup.mem_top _,t⟩⟩

def evalOrZero (x : X) : Y := if h : x ∈ S.domain then S.read ⟨x,h⟩ else 0

theorem eval_rel {x : X} {y : Y} (h : S.rel x y) : S.evalOrZero x = y := by
  have m : x ∈ S.domain := ⟨_,h⟩
  rw [evalOrZero,dif_pos m]
  exact S.unique (S.graph _) h

theorem pull_price (p : Bound D E b) : Bound (S.back D) (S.back E) b := by
  obtain ⟨c,h⟩ := p
  refine ⟨c ∘ S.evalOrZero,?_⟩
  rintro _ ⟨_,a,t⟩ _ ⟨_,f,u⟩ e
  rw [Function.comp_apply,Function.comp_apply,S.eval_rel t,S.eval_rel u] at e
  exact ⟨_,h _ a _ f e,S.sub t u⟩

theorem pull_stages (s : Stages G b D E n) : Stages G b (S.back D) (S.back E) n := by
  induction s with
  | same => exact .same
  | extend h le cost _ ih =>
    exact .extend (S.back_stable h) (S.back_mono le) (S.pull_price cost) ih

theorem interval (s : Stages G b (⊥ : AddSubgroup Y) ⊤ n) :
    Stages G b S.kernel S.domain n := by
  have t := S.pull_stages s
  rwa [S.back_bot,S.back_top] at t

end QIso.Tensor.Section
