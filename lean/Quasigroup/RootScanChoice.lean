import Quasigroup.RootScanGate
import Quasigroup.LinearScanCorrect

/-! The specific chart returned by the scan meets the structural restriction, with at most ten tail dimensions and the full index charge including the center. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Trim
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)
open Subgroup
variable (O : Polar.Model T.K T.E.U)
    (h : (T.E.aut T.overK).range = ⁅isometries O,isometries O⁆)
    (B : FormScan.Table D.V) (c : T.K)
    (matchB : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))
open Hyperbolic PlaneScan
variable (std : Standard O.s) (wide : 19 ≤ T.rank)

include h std wide

theorem chosen (C : Polar.Chart O (Trim.pairs T.rank)) :
    ∃ U : Choice T, ∀ g, T.E.aut T.overK g ∈
      (elementaryGroup O.s (Fin (Trim.pairs T.rank))).map (Trim.embed C) ↔
      g ∈ U.S.domain := by
  have many : 4 < Trim.pairs T.rank := by unfold Trim.pairs; omega
  obtain ⟨J,hi,z,e⟩ := Trim.split C many T.faithful_map h
  have bounds := Trim.shape T.rank
  have k : T.rank = 2*Trim.pairs T.rank + finrank T.K C.W := C.rank
  have price : J.domain.index ≤ Nat.card T.E.U ^ 13 :=
    z.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  rw [T.E.size,←pow_mul,←T.volume,Nat.mul_comm] at price
  refine ⟨⟨.split O std C,J,hi,price,e⟩,fun g => ?_⟩
  have eq := LinearScan.inside T.faithful_map
    ((Trim.embed C).comp (elementaryGroup O.s (Fin (Trim.pairs T.rank))).subtype) J e g
  rw [MonoidHom.range_comp,range_subtype] at eq
  exact eq.symm

include gen M P matchB in
theorem correct (nz : c ≠ 0) :
    let R := solve S D B (Trim.pairs D.rank)
    ∃ U : Choice T, ∀ g, (gate D B R).test g = true ↔ g ∈ U.S.domain := by
  obtain ⟨⟨C,l⟩,_,_⟩ := solved T S gen D M P O h B c matchB (by omega) nz
  obtain ⟨U,m⟩ := chosen T O h std wide C
  exact ⟨U,fun g => (tests D B M c O C nz matchB _ l g (T.E.aut T.overK g)
    (fun _ => rfl)).trans (m g)⟩

end QIso.RootScan

