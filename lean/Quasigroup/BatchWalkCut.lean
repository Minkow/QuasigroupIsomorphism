import Quasigroup.BatchWalkFibres
import Quasigroup.NameLiftTrack

/-! Use a two-color predicate on ordered pairs, then descend with a single stored comparison for the given parameter. Quotienting preserves the three-parameter law. -/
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

structure Track (G X Y : Type u) [Group G] where
  out : State G
  maps : Motion out X Y

def colors (p : X → α) (z : X × X) : ULift.{u} Bool := ⟨decide (p z.1 = p z.2)⟩

namespace Track
variable (a : Access G n c ε) [Fintype X] [Fintype Y] (T : Track G X Y)
  (p : X → α) (q : Y → β)
  (cap : Nat.card (X × X) ≤ limit n ε)

def test := paint a T.maps.pairs cap (colors p) (colors q)

omit [Fintype Y] in
theorem passes (g : G) :
    Has (T.test a p q cap).state g ↔ ∃ t : Has T.out g, Same p q (T.maps.act g t) := by
  rw [test,Has,←(paint _ _ _ _ _).correct]
  apply exists_congr
  intro t
  constructor
  · intro h x y
    have v := congrArg ULift.down (h (x,y))
    exact decide_eq_decide.mp v
  intro h z
  exact congrArg ULift.up (decide_eq_decide.mpr (h z.1 z.2))

def restrict (s : State G) (keep : ∀ g, Has s g → ∃ t : Has T.out g, Same p q (T.maps.act g t)) :
    Track G (Image p) (Image q) where
  out := s
  maps := {
    act := fun g h => down p q _ (keep g h).choose_spec
    triple := by
      intro r j k l u v w t e x y eq
      obtain ⟨z,rfl⟩ := all p x
      let y' := (T.maps.act j (keep j v).choose).symm (T.maps.act k (keep k w).choose z)
      have same : T.maps.act k (keep k w).choose z =
          T.maps.act j (keep j v).choose y' := (apply_symm_apply _ _).symm
      have d : y = mark p y' := by
        apply (down p q _ (keep j v).choose_spec).injective
        rw [←eq,down_mark,down_mark,same]
      rw [d,down_mark,down_mark,T.maps.triple _ _ _ _ e z y' same]
  }

def cut : Bill (Track G (Image p) (Image q)) 1 n c ε :=
  let h := T.test a p q cap
  ⟨T.restrict p q h.state (fun g => (T.passes a p q cap g).mp),
    h.spent,by simpa only [Nat.cast_one,one_mul] using h.paid⟩

end Track
end QIso.BatchWalk

