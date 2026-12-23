import Quasigroup.FibreScaleInitial
import Quasigroup.FibreScaleInner
import Quasigroup.FibreReadBoard
import Quasigroup.FibreReadKernel
import Quasigroup.FibreReadEdge

/-! Each comparison carries one faithful display and the projection into the old model. Use the same old model for every subsequent restriction and the joint image on a row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open FibreArchive FibreAction FibreScale FibreMeter KnownBoard PrimeCuts Carry
variable [Finite O] [Finite G]

structure Provider (O : Type u) [Group O] [Finite O] (n k c : ℕ) (ε : ℝ) where
  w : FibreScale.Ready n c ε
  top : k ≤ tableZ n ε ^ 6
  l : List Axis.{u}
  p : WideBoard.Model O l n c ε
  law : Laws.{u} c

structure Support (π : G →* O) (n k : ℕ) where
  A : Board G
  based : A.Based
  width : A.degree ≤ 2*maximum n k
  bound : Bound π n k 1

namespace Provider
variable (p : Provider O n k c ε) {π : G →* O} (B : Support π n k)

def access : Access G (enlarge n ε) c (tune ε) :=
  FibreScale.access p.w p.top p.p π (B.bound.paid (by decide)) p.law B.A B.based
    (B.width.trans ((Nat.le_add_right _ _).trans (degree_plus p.w p.top)))

include p in
theorem room (size : Fintype.card α ≤ n) : Room α (enlarge n ε) :=
  ⟨p.w.lifted.core.big,Nat.card_eq_fintype_card.trans_le (size.trans (expands p.w.toReady))⟩

include p in
theorem positions (V : Family P) (size : Fintype.card α ≤ n) :
    Nat.card (V.Strip 3) ≤ NameBoard.limit (enlarge n ε) (tune ε) := by
  refine (FibreLink.positions p.w.toReady size V .base).trans (le_trans ?_ (slots p.w p.top))
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

def colors (d : ℕ) (h : d ≤ 2*k) :
    Colors G (inner n c ε) (FibreLink.profile p.w.toReady d).slots where
  ask _ _ _ S D f h :=
    let t := BatchBook.colors (p.access B) p.w.lifted S D f h
    ⟨t.state,t.weight,t.paid.trans (discount p.w)⟩
  ok _ _ _ S D t e f g :=
    BatchBook.colors_ok (p.access B) p.w.lifted S D f g t (e.trans
      (slots_of p.w p.top _ (by dsimp [FibreLink.profile]; omega)
        (by change 6 ≤ 12; decide) le_rfl le_rfl))

end Provider

end QIso.FibreRead

