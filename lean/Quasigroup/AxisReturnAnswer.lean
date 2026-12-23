import Quasigroup.AxisReturnSolve
import Quasigroup.AxisReturnInvoice

/-! Supply the restored coset together with the count for this very call. The result is valid for every residual image, including the soluble and trivial ones. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 462000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

open AxisScale FibreResidual

def answer : FibreGrid.Reply s.fibre (KnownBoard.fee n c ε) := by
  let u := prepared p size room A f S M s
  have h := seed_size p.w p.top p.p (map f S M) (controlled p size room f S M) p.law
    (front A f S M) (faithful A f S M) (keys s) (generates s)
  exact result p.w u.joint p.law (front A f S M) (faithful A f S M)
    (points p A f S M) p.p.room h (solved p size room t A f S M ne s) u.extra u.bound

def finish : FibreGrid.Reply s.fibre (KnownBoard.fee n (BatchFee.step c) ε) := by
  let y := answer p size room t A f S M ne s
  let L := f.equations C.A
  let d := depth n ε
  let u := FibreResidual.work (system L d).length (directions L d).length 0
  refine ⟨y.toSmall,u+y.spent,?_⟩
  rw [Nat.cast_add]
  have hz := FibreLink.positive p.w.toReady
  have e := equations L size p.w.core.big hz p.top (FibreSlot.cap t f)
  have w := FibreResidual.width L size p.w.core.big hz p.top (FibreSlot.cap t f)
  exact (add_le_add (payable p.w p.top e w (Nat.zero_le _)) y.paid).trans (sum_fee p.w)

end QIso.AxisReturn

