import Quasigroup.PositionScanTransfer

/-! Apply the representation to the actual last board and the right action constructed from a sifting table. Its point stabilizers are bounded using the degree of this board. -/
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

def model : letI := L.property.right fix
            Model Z.cut.data.view.range W.X q.axes a := by
  letI := L.property.right fix
  exact q.atlas.useOn limit

abbrev Supply : Type u :=
  letI := L.property.right fix
  Model.Supply (model L W fix q limit) q.price ℕ

def fallback : Supply L W fix q limit := by
  letI := L.property.right fix
  exact (model L W fix q limit).baseline q.price ℕ

variable (data : Supply L W fix q limit)

def methods (U : List Y) (m : ℕ) (s : Supply L W fix q limit) :
    Coupled.Methods Z.cut.J Z.cut.data.view.range W.X ℕ := by
  letI := L.property.right fix
  exact Model.Supply.methods (M := model L W fix q limit) (b := q.price)
    s Z.cut.data.view.rangeRestrict U m

include sz base in
theorem good : L.property.Ready fix (methods L W fix q limit U m data) := by
  letI := L.property.right fix
  exact Model.Supply.valid (M := model L W fix q limit) (b := q.price)
    data Z.cut.data.view.rangeRestrict U m sz (cutBase base Z.cut.J)

end QIso.PositionScan

