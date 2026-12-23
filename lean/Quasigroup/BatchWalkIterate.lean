import Quasigroup.BatchWalkStep

/-! The equality test must run once on a stationary layer. Reaching the last new point alone would not check all products involving that point. -/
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
open Grow
variable [Fintype α] [Fintype β] {A : Set α} {B : Set β}
   (P : Table α) (Q : Table β)
   (a : Access G n c ε) (m : Room α n)

namespace Track
variable (T : Track G ↥A ↥B)

def build : (k : ℕ) → Bill (Track G ↥(layer P A k) ↥(layer Q B k)) k n c ε
  | 0 => Bill.just T
  | k+1 => (build k).attach (fun R => R.step P Q a m)

theorem through (k : ℕ) (g : G) (f : α → β) (inj : Set.InjOn f (P.gen A)) :
    (T.build P Q a m k).data.Reads g f ↔ T.Reads g f ∧
      ∀ j < k, Product P Q (layer P A j) f := by
  induction k with
  | zero =>
    change T.Reads g f ↔ _
    simp
  | succ k ih =>
    change (((T.build P Q a m k).data).step P Q a m).data.Reads g f ↔ _
    have t : Set.InjOn f (more P (layer P A k)) := inj.mono (top P A (k+1))
    rw [step_read,and_iff_left t,ih,and_assoc]
    exact and_congr_right fun _ => (Nat.forall_lt_succ_right).symm

def move {A' : Set α} {B' : Set β} (r : A = A') (t : B = B') : Track G ↥A' ↥B' :=
  r ▸ t ▸ T

omit [Fintype α] [Fintype β] in
theorem move_iff {A' : Set α} {B' : Set β} (r : A = A') (t : B = B') (g : G) (f : α → β) :
    (T.move r t).Reads g f ↔ T.Reads g f := by
  subst A' B'
  rfl

def full (b : Nat.card β ≤ n) : Bill (Track G ↥(P.gen A) ↥(Q.gen B)) (n+1) n c ε :=
  (T.build P Q a m (n+1)).map (fun U =>
    U.move (stationary _ _ (m.size.trans (Nat.le_succ _))) (stationary _ _ (b.trans (Nat.le_succ _))))

theorem full_read (b : Nat.card β ≤ n) (g : G) (f : α → β) (inj : Set.InjOn f (P.gen A)) :
    (T.full P Q a m b).data.Reads g f ↔ T.Reads g f ∧ Product P Q (P.gen A) f := by
  simp only [full,Bill.map,move_iff,through P Q a m T _ g f inj]
  constructor
  · rintro ⟨h,r⟩
    have t := r n (Nat.lt_succ_self n)
    rw [stationary _ _ m.size] at t
    exact ⟨h,t⟩
  exact fun ⟨h,r⟩ => ⟨h,fun j _ x i y k => r _ (top _ _ _ i) _ (top _ _ _ k)⟩

end Track
end QIso.BatchWalk

