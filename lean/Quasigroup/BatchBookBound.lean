import Quasigroup.BatchBookDomain

/-! A family of formal records costs one record-search tree with all its comparison and leaf fees. The bound uses only the group order and the lengths of the input lists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBook
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable (A : Relation G T) [DecidableEq A.Class] (U V : List T)
    (p : Item G T n (BatchFee.step c) ε) (h : A.Correct (erase p))
    (a : BatchWalk.Access G n c ε) (w : NameBoard.Ready n c ε)
    (r : G) (S : List G)

variable [Finite G] (order : Nat.card (groupOf S) ≤ 2^(6*costLog n*costLog n))
    (left : U.length ≤ 2^(2*costLog n)) (right : V.length ≤ 2^(2*costLog n))

include h order left right

theorem answer :
    let t := book A U V p a w r S
    (reply t.run.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ A.family U V g) ∧
      t.run.nodes + t.run.comparisons ≤ NameBoard.calls n ε := by
  have z : 0 < tableZ n ε := lt_of_lt_of_le (by decide) w.many
  let k := NameBoard.cut n ε
  obtain ⟨t,ok,e⟩ := local_spec A U V p h a w r S (6*costLog n/k) (2^(k*costLog n))
  have y := Records.reduction t (A.names U) (A.names V) r S
    (a := 6) (b := 2) (k := k) z (by unfold k NameBoard.cut; norm_num) w.spread order
    (by simpa only [Relation.names,List.length_map] using left)
    (by simpa only [Relation.names,List.length_map] using right) ok
  unfold k at e
  simp only [book,Tests.solve_run,e]
  exact ⟨fun g => (and_congr_right (fun _ => (A.family_iff U V g).symm)).trans (y.1 g),y.2.1⟩

theorem cost :
    ((book A U V p a w r S).total:ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε :=
  BatchFee.charge w _ (answer A U V p h a w r S order left right).2
end QIso.BatchBook

