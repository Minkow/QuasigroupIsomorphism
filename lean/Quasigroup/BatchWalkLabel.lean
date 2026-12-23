import Quasigroup.BatchWalkBinding

/-! At the last stage compare a common palette and carry the resulting parameter action. The price and the generator bound belong to the very same answer. -/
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
variable [Fintype X] (a : Access G n c ε) (T : Track G X Y)
  (cap : Nat.card X ≤ limit n ε) (u : X → D) (v : Y → D)

def check : Bill (Track G X Y) 1 n c ε :=
  let w := paint a T.maps cap u v
  ⟨⟨w.state,T.maps.below (fun g h => ((w.correct g).mpr h).choose)⟩,w.spent,by
    simpa only [Nat.cast_one,one_mul] using w.paid⟩

theorem check_out : Compact n (T.check a cap u v).data.out :=
  (paint a T.maps cap u v).compact

theorem check_iff (g : G) (p : X → α) (q : Y → β) (f : α → β) :
    (T.check a cap u v).data.Binds g p q f ↔ ∃ t : Has T.out g,
      (∀ x, q (T.maps.act g t x) = f (p x)) ∧ ∀ x, u x = v (T.maps.act g t x) := by
  let w := paint a T.maps cap u v
  constructor
  · rintro ⟨h,z⟩
    have k := (w.correct g).mpr h
    exact ⟨k.choose,z,k.choose_spec⟩
  rintro ⟨t,z,k⟩
  exact ⟨(w.correct g).mp ⟨t,k⟩,z⟩

end Track
end QIso.BatchWalk

