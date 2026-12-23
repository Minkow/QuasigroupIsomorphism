import Quasigroup.RowScanDegrees

/-! Run the two traversals from one fixed system of ordered block layouts and one measured ambient degree. No subgroup of the second traversal is supplied. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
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

def fromBundle (l : ℕ) (gen : groupOf S = ⊤) (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) (vol : ∑ i, (Z.F.Q i).a ≤ A.vectors.length) : List G :=
  letI := A.dec
  let a := A.vectors.length
  let T := initial A S E Z l
  (second Z.F E.flag.changeGroup Z.axes E.probes (2*p^a) Z.order (applyTo Z.F P l) T
    A.vectors a vol (cheap.trans (Nat.div_le_self _ _)) law E.flag.full
    (initial_exact A S gen E f law cheap large Z vol)).2

include gen f law cheap large vol
theorem from_exact (wide : 19 ≤ l) :
    let R := fromBundle A S E P Z l gen f law cheap large vol
    (∃ M : WideCut G p A.vectors.length l, groupOf R = M.cut.domain) ∧
      2^R.length ≤ Nat.card G := by
  letI := A.dec
  letI := A.present
  have size : Nat.card V ≤ 2*p^A.vectors.length :=
    (Nat.le_add_left _ (Nat.card E.Points)).trans (E.bound A)
  obtain ⟨M,_,_,a,b⟩ := second_exact Z.F vol (cheap.trans (Nat.div_le_self _ _)) law
    E.flag.changeGroup E.flag.full (E.flag.soluble f) (E.flag.kernel_eq f)
    wide (large.trans (Nat.div_le_self _ _)) Z.axes E.probes (2*p^A.vectors.length) Z.order
    (applyTo Z.F P l) (sound Z.F P l) _ (initial_exact A S gen E f law cheap large Z vol)
    A.vectors E.probes_base (degree A E Z vol) (A.base f p) size
  exact ⟨⟨M,a⟩,b⟩

end QIso.RowScan

