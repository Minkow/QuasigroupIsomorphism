import Quasigroup.RowScanFrom

/-! Dispatch on the actual composition flag. If every layer is short the core suffices for every possible wide cut. Otherwise share the computed bundle of layouts between both passes. -/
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

def localKeys (l : ℕ) (gen : groupOf S = ⊤) (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) : List G :=
  if E.narrow l then E.kernelKeys A S else
    fromBundle A S E P (E.bundle gen) l gen f law cheap large
      ((E.volume gen).le.trans_eq (A.length p).symm)

include gen f law cheap large
theorem local_exact (wide : 19 ≤ l) :
    let R := localKeys A S E P l gen f law cheap large
    (∃ M : WideCut G p A.vectors.length l, groupOf R = M.cut.domain) ∧
      2^R.length ≤ Nat.card G := by
  by_cases h : E.narrow l = true
  · rw [localKeys,if_pos h]
    letI := A.present
    obtain ⟨M⟩ := wide_cut law f (A.length p).ge (cheap.trans (Nat.div_le_self _ _)) wide
    have a := M.below_first
    rw [E.early f h,E.flag.kernel_eq f] at a
    have b : core p G ≤ M.cut.domain := M.lower.trans (Subgroup.map_subtype_le _)
    obtain ⟨s,k⟩ := E.kernel_exact A S gen f
    exact ⟨⟨M,s.trans (le_antisymm b a)⟩,k⟩
  rw [localKeys,if_neg h]
  exact from_exact A S gen E P f law cheap large (E.bundle gen) _ wide

end QIso.RowScan

