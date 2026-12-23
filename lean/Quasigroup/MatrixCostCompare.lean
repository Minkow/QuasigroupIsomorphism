import Quasigroup.MatrixCostBill

/-! Two weighted traversals make the same decisions. A pointwise factor between their leaf charges also bounds the total, including early exits. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type r} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

open MaskMeter Soluble
variable {I : Type r} [DecidableEq I] [MulAction G I] (atom : Atomic G I)
    (x y : G → List G → I → ℕ) (member : G → List G → Bool)

def track (u : G) (S : List G) (i : I) := (atom u S i,x u S i)

theorem compare (h : ∀ u S i, x u S i ≤ b*y u S i) :
    Follows b (MaskMeter.run (track atom x) member) (MaskMeter.run (track atom y) member) := by
  have A (j : ℕ) :
      Follows b (MaskMeter.walk (track atom x) member j) (MaskMeter.walk (track atom y) member j) := by
    induction j with
    | zero => rw [MaskMeter.walk,MaskMeter.walk]; exact fun _ _ _ => MaskMeter.empty _
    | succ j ih =>
      rw [MaskMeter.walk,MaskMeter.walk]
      apply MaskMeter.trim
      intro u S U
      dsimp only
      by_cases e : 1 < U.toFinset.card
      · rw [if_pos e,if_pos e]
        exact MaskMeter.split ih _ _
      rw [if_neg e,if_neg e]
      cases U with
      | nil => exact MaskMeter.empty _
      | cons i L => exact ⟨rfl,rfl,h u S i⟩
  exact fun u S U => A U.toFinset.card u S U

def gather (a : G → List G → I → Bill n b) (member : G → List G → Bool)
    (u : G) (S : List G) (L : List I) :
    Bill ((execute atom member u S L).leaves*n) b := by
  let req := fun t T i => (a t T i).requests
  let cost := fun t T i => (a t T i).work
  let r := MaskMeter.run (track atom req) member u S L
  let c := MaskMeter.run (track atom cost) member u S L
  have f := MaskMeter.comparable atom (track atom req) (fun _ _ _ => rfl)
    (fun t T i => (a t T i).fits) member u S L
  have g := compare atom cost req member (fun t T i => (a t T i).limit) u S L
  exact ⟨r.leaves,c.leaves,f.cost.trans_eq (Nat.mul_comm _ _),g.cost⟩

end QIso.MatrixCost

