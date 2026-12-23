import Quasigroup.FibreLinkCache

/-! Equality of any two translates reduces to membership in one stored coset. In particular it makes no further entry calls. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix.Anchors
variable {R : Matrix G I J} (a : R.Anchors)
    (member : G → List G → Bool)
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (U : List (Cell G I J)) (h : ∀ i j, (reply (read U i j)).Correct (R.edge i j))

def matchesPair (x y : G × (I ⊕ J)) : Bool :=
  BatchMemo.accepts member (change (a.rep x.2) (a.adjust y.2) (y.1⁻¹*x.1))
    (read U (a.index x.2) (a.col (a.index y.2)))

include ok h
theorem matches_iff (x y : G × (I ⊕ J)) :
    a.matchesPair member U x y = true ↔ a.relation.equivalent x y := by
  rw [matchesPair,BatchMemo.accepts_iff member ok,←h,Relation.equivalent,a.allows]

def equality : DecidableEq a.relation.Class :=
  @Quotient.decidableEq _ a.relation.classes (fun x y =>
    decidable_of_iff _ (a.matches_iff member ok U h x y))

theorem decision (x y : G × (I ⊕ J)) :
    letI := a.equality member ok U h
    decide (a.relation.tag x.1 x.2 = a.relation.tag y.1 y.2) = a.matchesPair member U x y := by
  letI := a.equality member ok U h
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((a.relation.tag_eq _ _ _ _).trans
    (a.matches_iff member ok U h x y).symm))

end Matrix.Anchors

end QIso.FibreLink

