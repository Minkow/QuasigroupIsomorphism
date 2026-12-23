import Quasigroup.FibreWindowProject
import Quasigroup.FibreResidualDispatch

/-! Apply the derived-image test to the subgroup returned by the root comparisons. The callback is used only on the nonsoluble image. Both branches retain the actual short coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

abbrev Leftover (c : ℕ) :=
  hard (M.laws f) S (depth n ε) → FibreGrid.Reply s.fibre (KnownBoard.fee n c ε)

include p size room in
theorem order :
    Nat.card ((M.laws f).answer S (depth n ε)) ≤ 2^steps n k :=
  (Nat.card_le_card_of_injective _
    ((M.laws f).answer S (depth n ε)).subtype_injective).trans
    (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C)

def evaluate (other : Leftover f S M s c) :
    FibreGrid.Reply s.fibre (KnownBoard.fee n (BatchFee.step c) ε) := by
  have h := order p size room f S M
  let r := dispatch (realLift t A.A) s A.A.base A.A.based h (FibreScale.one p.w c) other
  let L := f.equations C.A
  let d := depth n ε
  let q := work (system L d).length (directions L d).length (last s A.A.base (steps n k)).length
  refine ⟨r.toSmall,q+r.spent,?_⟩
  rw [Nat.cast_add]
  have hz := FibreLink.positive p.w.toReady
  have e := equations L size p.w.core.big hz p.top (FibreSlot.cap t f)
  have w := width L size p.w.core.big hz p.top (FibreSlot.cap t f)
  have u := last_size s A.A.base A.A.based h
  exact (add_le_add (payable p.w p.top e w u) r.paid).trans (sum_fee p.w)

end QIso.FibreResidual

