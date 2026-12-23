import Quasigroup.PositionScanBoard

/-! Return the full transporter from the paired recursion, using support and flag calculations on the right. No compatibility of the translation choices is assumed. -/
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

def run (U : List Y) (m : ℕ) :=
  L.property.run fix O (Isolation.all_keys A.split.2.2.1) (methods L W fix q limit U m data)
    (member := Sims.member U m)

def result : W.Answer :=
  L.property.answer fix O (Isolation.all_keys A.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) _ (good L W fix sz base q limit data)

theorem state : (result A L W fix O sz base q limit data).val =
    (run A L W fix O q limit data U m).state := rfl

include sz base in
theorem work {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    let out := run A L W fix O q limit data U m
    out.nodes ≤ W.degree^(Factors.Common.exponent c+2) ∧
    out.leaves ≤ W.degree^(Factors.Common.exponent c+1) := by
  letI := solvent Z.cut.J b
  exact L.property.work fix O (Isolation.all_keys A.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) _ (good L W fix sz base q limit data) size law

end QIso.PositionScan

