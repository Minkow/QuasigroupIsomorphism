import Quasigroup.TallyProposals

/-! Count all tested point pairs, even those at which a target block is too large to proceed. The final cap operates only after collecting and charging the candidates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable (b : Setup α n z s) (V : View (pos H (p::L)) Q)
variable {l : List Axis.{u}} (W : Chart p n z)
  (c : ReadyFor (H.scope p.mark) V.localStage z)
variable (x y : ↥W.U.extension)
variable (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d)

def pairs :=
  ((V.charts W c).map (fun Z => Z.extension.card^2)).sum

include b in
theorem pairs_bound : pairs V W c ≤ cap n z := by
  rw [pairs]
  have h := (V.charts_cap W c).trans (chart_slots b V c)
  apply le_trans _ (point_slots b)
  apply le_trans _ (Nat.mul_le_mul_right (n^2) h)
  apply Miller.Count.sum
  intro Z _
  exact Nat.pow_le_pow_left
    ((card_le_univ Z.extension).trans ((V.stage.local_card V.top).trans b.ambient)) _

def pair : Batch (enlarged H (p::L) (W.both x y)) Q :=
  if h : ReadyFor (H.scope p.mark) V.localStage z then
    ⟨(V.pool z).card + pairs V W h, proposals V W h x y⟩
  else Batch.empty

theorem pair_eq (h : Stage.LargePair W.U x y) (ambient : Fintype.card α ≤ n) :
    (pair V W x y).release (pairCount n z H (W.oneBlock x) (W.oneBlock y)) =
      (V.pair W x y h ambient).branches := by
  rw [pair,View.pair]
  split
  · apply Batch.cap_eq
    exact erased V W _ x y
  simp [Batch.empty,Batch.release,Fork.nil]

include b ok room in
theorem pair_good : (pair V W x y).Good s l n z := by
  rw [pair]
  split
  next h =>
    exact ⟨Nat.add_le_add (pool b V h) (pairs_bound b V W h),proposals_bound b V W h x y,
      proposals_good b V W h x y ok room⟩
  exact Batch.zero

end QIso.Follow.Tally

