import Quasigroup.SparseRotationSelect

/-! The minimizing rotation occurs twice exactly when the string has a nonzero period. A tying shift always has an occupied origin. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

variable {W : Bag R Z}

theorem no_period (h : Present W) :
    (∀ a ∈ support W, label W a = label W (time W) → a = time W) ↔
      ¬Periodic (counts W) := by
  constructor
  · rintro u ⟨b,ne,hb⟩
    have eq : label W (time W + b) = label W (time W) := by
      rw [same]
      funext j
      rw [rotate,rotate,←add_assoc,hb]
    exact ne (add_eq_left.mp (u _ ((occupied_iff eq).mpr (chosen h).1) eq))
  intro p a _ eq
  exact unique (T := rotate (counts W) (time W)) p (congrFun (same.mp eq)) (fun _ => rfl)

theorem criterion (h : Present W) :
    (∀ t ∈ options W, (ofLex t).1 = (ofLex (winner (options W))).1 →
      (ofLex t).2 = (ofLex (winner (options W))).2) ↔ ¬Periodic (counts W) := by
  rw [(chosen h).2,←no_period h]
  constructor
  · exact fun k a m => k _ (Finset.mem_image_of_mem _ m)
  intro k t m
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
  exact k _ ha

theorem free (h : Present W) (p : ¬Periodic (counts W)) :
    tag W = some (label W (time W)) := by
  unfold tag code output
  dsimp only
  rw [if_pos (decide_eq_true ((criterion h).mpr p)),(chosen h).2]
  rfl

theorem tied (h : Present W) (p : Periodic (counts W)) :
    tag W = none := by
  unfold tag code output
  dsimp only
  rw [if_neg (fun e => (criterion h).mp (of_decide_eq_true e) p)]

end QIso.SparseRotation

