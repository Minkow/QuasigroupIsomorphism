import Quasigroup.BatchWalkBinding

/-! Reading a quotient is equivalent to reading all its labelled positions and reflecting equality. This includes collisions between old points and newly formed products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

namespace Track
variable (a : Access G n c ε) [Fintype X] [Fintype Y] (T : Track G X Y)
  (p : X → α) (q : Y → β) (cap : Nat.card (X × X) ≤ limit n ε)

theorem before {g : G} (h : Has (T.cut a p q cap).data.out g) : Has T.out g :=
  ((T.passes a p q cap g).mp h).choose

theorem act_mark {g : G} (h : Has (T.cut a p q cap).data.out g) (x : X) :
    (T.cut a p q cap).data.maps.act g h (mark p x) =
      mark q (T.maps.act g (T.before a p q cap h) x) :=
  down_mark p q _ ((T.passes a p q cap g).mp h).choose_spec x

theorem cut_read (g : G) (f : α → β) :
    (T.cut a p q cap).data.Reads g f ↔ T.Binds g p q f ∧ Set.InjOn f (Set.range p) := by
  constructor
  · intro t
    refine ⟨?_,((T.cut a p q cap).data.bij t).injOn⟩
    obtain ⟨h,u⟩ := t
    refine ⟨T.before a p q cap h,fun x => ?_⟩
    have m := u (mark p x)
    rw [act_mark] at m
    exact m
  rintro ⟨⟨h,u⟩,inj⟩
  have eq : Same p q (T.maps.act g h) := by
    intro x y
    rw [u,u]
    exact ⟨congrArg f,fun e => inj ⟨x,rfl⟩ ⟨y,rfl⟩ e⟩
  refine ⟨(T.passes a p q cap g).mpr ⟨h,eq⟩,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := all p z
  rw [act_mark]
  exact u x

end Track
end QIso.BatchWalk

