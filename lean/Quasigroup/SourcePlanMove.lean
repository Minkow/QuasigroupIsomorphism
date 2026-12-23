import Quasigroup.SourcePlanPairs

/-! Keep the child configuration, number of target slots and source operation together. The block scan uses pairs of extension points even if many points determine the same block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}

structure Move (n z : ℕ) (C : Config P) where
  next : Config P
  slots : ℕ
  event : Event n z C next slots

def move (e : Event n z C D k) : Move n z C := ⟨D,k,e⟩

def byBlocks (b : Setup α n z s) (L : List (Page H)) (W : Chart p n z) :
    Move n z (pos H (p::L)) := by
  let P := fun d : ↥W.U.extension × ↥W.U.extension => LargePair W.U d.1 d.2
  letI : DecidablePred P := blockDec W
  cases scan P (pairs ↥W.U.extension) with
  | hit d _ h => exact move (Event.pair p L W d.1 d.2 h)
  | miss h =>
    refine move (Event.joint p L W ?_)
    exact (W.U.partition (valid W.r) b.ready.largeZ).resolve_left
      (by rintro ⟨x,y,u⟩; exact h _ (all_pairs x y) u)

theorem fit (large : large z) : B z + 3 ≤ z^12 := by
  have q := large.row
  have a := large.pos
  have f : B z + 3 ≤ (B z + 3)*(8*z) := Nat.le_mul_of_pos_right _ (by omega)
  exact (f.trans q).trans (Nat.pow_le_pow_right a (by decide))

def dropOf (b : Setup α n z s) (r : (H.scope p.mark).Slow z)
    (F : (data r).Rejection (H.localMark p.mark)) : Drop p z := by
  refine ⟨r,F,F.outside,F.small,?_⟩
  intro γ _ R Y f
  refine ⟨?_,F.cover (f.induced r rfl).aligned (fit b.ready.largeZ)⟩
  rw [Page.tuples,Fintype.card_congr f.action]
  exact F.count

end QIso.SourcePlan

