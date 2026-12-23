import Quasigroup.PositionScanCharge
import Quasigroup.PositionScanRun

/-! Bound a single actual terminal execution. A left node, a right request, a flag node and a restricted matrix query are the four units being charged. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan Shifts Short VectorModel Separation FlagScan VectorChain
open Carry Wiring ExplicitPosition
universe u v
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1200000
variable {C R : Type u} [Group C] [Group R] {I : Type u} {X : I → Axis.{u}}
    {a h d : ℕ}

variable {G : Type u} [Group G] {Z : KernelScan.Output G} {n r b p m : ℕ}
    (A : Access Z b r p n) (L : TableFor Z b) (W : Board Z.cut.J)
    (fix : W.Fixed (VectorChain.kernel Z b)) (O : Deck W.X)
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U)
    (q : Charts Z.cut.data.view.range h d a) (limit : W.degree ≤ h)
variable (data : Supply L W fix q limit)

def tariff (d c N : ℕ) :=
  N^(Factors.Common.exponent c+2) + (N+1)*rate d*N^(Factors.Common.exponent c+1)

def priceTable (U : List Y) (m : ℕ) :
    MaskMeter.Measure (methods L W fix q limit U m data) (rate d) := by
  letI := L.property.right fix
  let M := model L W fix q limit
  exact ⟨record M q.price data,colors M q.price data,price M q.price data⟩

def compute (U : List Y) (m : ℕ) : Schreier.State Z.cut.J × ℕ :=
  let o := L.property.billed fix O (Isolation.all_keys A.split.2.2.1)
    (methods L W fix q limit U m data)
    (priceTable L W fix q limit data U m) (member := Sims.member U m)
  (o.state,o.nodes+o.leaves)

theorem obs :
    (compute A L W fix O q limit data U m).1 =
      (result A L W fix O sz base q limit data).val :=
  (L.property.pays fix O (Isolation.all_keys A.split.2.2.1)
    (methods L W fix q limit U m data)
    (priceTable L W fix q limit data U m) (member := Sims.member U m)).eq

include sz base in
theorem amount {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    (compute A L W fix O q limit data U m).2 ≤ tariff d c h := by
  letI := solvent Z.cut.J b
  have e := L.property.measured fix O (Isolation.all_keys A.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) (methods L W fix q limit U m data)
    (priceTable L W fix q limit data U m) (good L W fix sz base q limit data) size law
  exact Nat.add_le_add (e.2.1.trans (Nat.pow_le_pow_left limit _))
    (e.2.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_right limit _))
      (Nat.pow_le_pow_left limit _)))

end QIso.PositionScan

