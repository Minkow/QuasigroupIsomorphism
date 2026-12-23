import Quasigroup.FlagScanBranch

/-! A table-scale bound for this branch only needs a positive z at most d. It has no dependence on a classification constant or a bound on group order. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


open PrimeCuts Subgroup
universe v
variable [Finite G] {I : Type u} (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (O : Deck I)



variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)

variable {d z L l : ℕ}

omit [Finite G] in
theorem narrow_budget [Fintype I] (zp : 0 < z) (small : z ≤ d) (mass : PrimeCuts.volume D ≤ 2^(L*d)) :
    (PrimeCuts.volume D)^(rankCut d z) ≤ 2^(2*L*d^2/z) := by
  apply (Nat.pow_le_pow_left mass (rankCut d z)).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le zp).mpr
  have b := (rounded (d := d) zp).2
  calc
    _ = (L*d)*(rankCut d z*z) := by ring
    _ ≤ (L*d)*(2*d) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem status [Finite Y] [Fintype I] (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ m) (zp : 0 < z) (small : z ≤ d)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) :
    let l := rankCut d z
    let n := 2^(2*L*d^2/z)
    match attempt D A S gen O U m l n with
    | none => ∃ i, ∃ j : (flagOf (D i) (A i) S gen).flag.I,
        l < ((flagOf (D i) (A i) S gen).flag.A j).size
    | some R => Complete (kernel D) n R := by
  dsimp only
  split
  · rename_i h
    exact witness D A S gen O U m h
  · exact accepted D A S gen O U m base deg (narrow_budget D zp small mass) (by assumption)
end QIso.FlagScan

