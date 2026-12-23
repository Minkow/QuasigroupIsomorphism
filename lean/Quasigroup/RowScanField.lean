import Quasigroup.RowScanProjection
import Quasigroup.CyclicFieldEntry
import Quasigroup.CyclicFieldSize

/-! From a source generating list, read the dimension over the actual commuting field in every active coordinate. It agrees with every permitted reference realization, including the one chosen by the mathematical restriction. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000

open FlagScan
variable (A : ∀ i, Deck (F.Q i).X) (L : List (Source F l))
    (gen : groupOf L = ⊤)

def readField (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (gen : groupOf L = ⊤) (i : I) :
    CyclicField.Data (Row F l i) (F.Q i).X :=
  CyclicField.compute _ (full F vol room law L gen i) (A i)

variable (cap : 8*d ≤ l^2) (i : I) (live : Live (F.Q i) (p^(l^2)))
include vol room law gen

include cap live in
theorem read_correct (T : Realization (Row F l i)) :
    let D := readField F A L vol room law gen i
    D.degree p = T.degree ∧ D.rank = T.rank ∧
    Nonempty (CyclicField.Data.Model D T.E.U T.K T.E.act) := by
  have h : l^2 < (F.Q i).a*T.rank :=
    (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp (live.order.trans_le T.price)
  have b := F.dimension vol i
  have big : 9 ≤ T.rank := by nlinarith
  haveI : (Row F l i).Normal := ⟨fun y hy x => Cut.normal _ _ x (mem_top _) y hy⟩
  obtain ⟨P⟩ := T.reading (F.irr i) (F.prim i) big
  have g := full F vol room law L gen i
  have e := CyclicField.numbers T P _ g (A i)
  exact ⟨e.1,e.2.2.1,CyclicField.compute_exact T P _ g (A i)⟩

theorem stored (i : I) :
    let D := readField F A L vol room law gen i
    D.q ≤ (A i).entries.length ∧
    (D.rows.map fun r => r.points.card).sum ≤ (A i).entries.length^2 := by
  obtain ⟨h,r,t⟩ := CyclicField.size _ (full F vol room law L gen i) (A i)
  exact ⟨r.trans h,t.trans (Nat.pow_le_pow_left h 2)⟩
end QIso.RowScan

