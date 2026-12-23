import Quasigroup.TerminalScanCounts
import Quasigroup.MaskMeterExecution

/-! The second projection is charged once for each actual masked problem. In the returned record, leaves now records the aggregate of the prices chosen by the caller. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
open Schreier Glue FlagScan
namespace Section
variable (p : Section D π back) (fix : B.Fixed (D ⊓ π.ker)) (O : Deck B.X)
    {S : List G} (gen : groupOf S = ⊤)
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (m : Coupled.Methods G C B.X ℕ)

variable {k : ℕ} (q : MaskMeter.Measure m k)

def billed := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  exact MaskMeter.measured (p.data fix O gen) m q B.source B.target member 1 S O.entries

theorem pays :
    MaskMeter.Same ((B.degree+1)*k) (p.billed fix O gen m q (member := member))
      (p.run fix O gen m (member := member)) := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  rw [Board.degree,Nat.card_eq_fintype_card]
  exact MaskMeter.charged (p.data fix O gen) m q B.source B.target member 1 S O.entries

include ok in
theorem measured [IsSolvable (G ⧸ D)] (good : p.Ready fix m) {c : ℕ}
    (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    let a := p.billed fix O gen m q (member := member)
    a.state = (p.answer fix O gen ok m good).val ∧
    a.nodes ≤ B.degree^(Factors.Common.exponent c+2) ∧
    a.leaves ≤ (B.degree+1)*k*B.degree^(Factors.Common.exponent c+1) := by
  have e := p.pays fix O gen m q (member := member)
  have h := p.work fix O gen ok m good size law
  exact ⟨e.eq,e.nodes.trans_le h.1,e.cost.trans (Nat.mul_le_mul_left _ h.2)⟩

end Section

end QIso.TerminalScan

