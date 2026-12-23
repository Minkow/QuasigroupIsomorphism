import Quasigroup.FibreMeetSolver
import Quasigroup.FibreMeetModel
import Quasigroup.FibreReadProvider

/-! One instance of the lifted color algorithm over a direct square solves every coset intersection on the visible base. Its point limit is verified independently of the order bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}
open FibreScale KnownBoard Clifford PrimeCuts
variable {k : ℕ} (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
open FibreAction
variable {O : Type u} [Group O] [Finite O] [Finite G]
    (p : WideBoard.Model O l n c ε) (π : G →* O) (q : Paid π n k)

open FibreRead
def access (law : KnownBoard.Laws.{u} c) (A : Board G) (h : A.Based)
    (e : A.degree ≤ enlarge n ε) :
    BatchWalk.Access (G × G) (enlarge n ε) c (tune ε) := by
  letI := (twice A).action
  have size : Nat.card (twice A).X ≤ enlarge n ε + (enlarge n ε)^2 := by
    change (twice A).degree ≤ _
    rw [degree]
    exact Nat.add_le_add e (e.trans (Nat.le_self_pow (by decide) _))
  exact (model w top p π q).access w.lifted law (twice A).labels.entries
    ((twice A).base (based A h)) size ((alphabet_size _).trans_le size)

def meet (U : Provider O n k c ε) {π : G →* O} (B : Support π n k) :
    Solver G (NameBoard.budget (enlarge n ε) c (tune ε)) := by
  have h : B.A.degree ≤ enlarge n ε :=
    B.width.trans ((Nat.le_add_right _ _).trans (degree_plus U.w U.top))
  let v := access U.w U.top U.p π (B.bound.paid (by decide)) U.law B.A B.based h
  have room : BatchWalk.Room B.A.X (enlarge n ε) := ⟨U.w.lifted.core.big,h⟩
  apply solver B.A v _ B.based
  rw [sq,Board.degree,←Nat.card_prod]
  exact room.square _ (h.trans (Nat.le_add_right _ _))

end QIso.FibreMeet

