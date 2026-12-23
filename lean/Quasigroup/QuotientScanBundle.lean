import Quasigroup.QuotientScanSecond
import Quasigroup.RowScanFrom

/-! Keep both parts of the local output. The list component agrees definitionally with the original two-pass implementation. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest RowScan
variable {p d l c : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] [Finite G] [DistribMulAction G V]
    (A : Deck V) (S : List G) (gen : groupOf S = ⊤)
    (E : Equipped p G V) (P : Planner.{u} p)
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c A.vectors.length ≤ l^2/2) (large : 8*A.vectors.length ≤ l^2/2)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
attribute [local instance] actOn decOn finiteProbes
variable (Z : Bundle p E.flag.W) (vol : ∑ i, (Z.F.Q i).a ≤ A.vectors.length)


def fromLayout (l : ℕ) (gen : groupOf S = ⊤) (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) (vol : ∑ i, (Z.F.Q i).a ≤ A.vectors.length) :
    Output G p l :=
  letI := A.dec
  let a := A.vectors.length
  let T := initial A S E Z l
  finish Z.F E.flag.changeGroup Z.axes E.probes (2*p^a) Z.order (applyTo Z.F P l) T
    A.vectors a vol (cheap.trans (Nat.div_le_self _ _)) law E.flag.full (E.flag.kernel_eq f)
    (initial_exact A S gen E f law cheap large Z vol)

include vol f gen law cheap large
theorem layout_exact (wide : 19 ≤ l) :
    let R := fromLayout A S E P Z l gen f law cheap large vol
    ∃ M : WideCut G p A.vectors.length l, Valid p A.vectors.length l R M := by
  letI := A.dec
  letI := A.present
  have size : Nat.card V ≤ 2*p^A.vectors.length :=
    (Nat.le_add_left _ (Nat.card E.Points)).trans (E.bound A)
  exact finished Z.F vol (cheap.trans (Nat.div_le_self _ _)) law E.flag.changeGroup Z.axes
    E.flag.full (E.flag.soluble f) (E.flag.kernel_eq f)
    wide (large.trans (Nat.div_le_self _ _)) E.probes (2*p^A.vectors.length) Z.order
    (applyTo Z.F P l) (sound Z.F P l) _ (initial_exact A S gen E f law cheap large Z vol)
    A.vectors E.probes_base (degree A E Z vol) (A.base f p) size

theorem first_component :
    (fromLayout A S E P Z l gen f law cheap large vol).list =
      fromBundle A S E P Z l gen f law cheap large vol := rfl

end QIso.QuotientScan

