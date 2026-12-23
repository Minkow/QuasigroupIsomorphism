import Quasigroup.LayerBillScreen
import Quasigroup.LayerBillTransport
import Quasigroup.CallCostProgram

/-! Only the branch with a prime match needs a tensor allowance. The other branch uses the soluble guide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open AxisProduct
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000


variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {r n : ℕ}
set_option synthInstance.maxHeartbeats 276000
set_option maxHeartbeats 3520000
set_option synthInstance.maxSize 13600

variable {Y : Type w} [MulAction G Y] [Finite Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^r)
    (vol : PrimeCuts.volume D ≤ 2^(L*d)) (facts : ClassicalFacts.{u,u,u} c)
    (supply : Supply (L := L) D large r n)


variable {j : ℕ} (pos : 0 < j) (size : N ≤ 2^j) (hp : m ≤ 2^j) (index : n ≤ 2^(28*j))
set_option maxHeartbeats 6090000
set_option synthInstance.maxHeartbeats 357000
set_option synthInstance.maxSize 15200

def ReadHard {h : ResidualScan.Hard D d z L m (B*d^2) N} {b : ℕ}
    (g : HardGuide D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N) h b) (u : ℕ) :=
  ∀ {K : Type u} [Group K] [Finite K] (f : K →* G) (inj : Function.Injective f)
    (Z : QuotientScan.Result K) (w : ResidualScan.Separated (ResidualScan.restrict D f) Z d z L)
    (member : Z.J → List Z.J → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (cap : Nat.card Z.J ≤ 2^(B*d^2)) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m)
    (ns : ¬IsSolvable τ.range), Read (g f inj Z w member ok cap le τ p small ns) u

def hard (space : ∀ p, p ≤ 2^(L*z) → MatrixCost.Room p r j) :
    ReadHard D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N)
      (byProgram D P large base pts vol facts supply pos size hp index) (2^(22*j)) := by
  intro K _ _ f inj Z w member ok cap X _ bound τ p _ small ns
  letI := Adic.perm τ (ZMod p)
  intro V _ _ _ R pass
  revert pass
  let E := w.alignment.rowsAt
  let e := w.alignment.iso
  letI := aligned_soluble e w
  have h := chart e P cap
  by_cases hit : ∃ i, primeAt (ResidualScan.restrict D f) w.alignment.rowsAt i = p
  · have k : p ≤ 2^(L*z) := by
      obtain ⟨i,rfl⟩ := hit
      exact prime_width P (D := ResidualScan.restrict D f) vol E i
    let y := supply f E vol (rows_le P (D := ResidualScan.restrict D f) vol E)
      (SliceLift.aligned e) h (CutRouter.present e ok) (CutRouter.model e ok) p k hit
    let T := inheritTrack base pts (f.comp Z.J.subtype)
      (inj.comp Z.J.subtype_injective) p
    simp only [byProgram,id_eq]
    intro proof
    rw [dif_pos hit]
    refine transportPlan (q := AxisProduct.program D P large base pts vol facts supply f inj Z w member ok cap bound τ p small ns) ?_
      (byDesign y.1 large y.2 facts T τ bound ok pos size (small.trans hp) index)
      (design y.1 large y.2 facts T τ bound ok pos size (small.trans hp) index (space _ k)) R proof
    simp only [AxisProduct.program]
    rw [dif_pos hit]
  simp only [byProgram,id_eq]
  intro proof
  rw [dif_neg hit]
  refine transportPlan (q := AxisProduct.program D P large base pts vol facts supply f inj Z w member ok cap bound τ p small ns) ?_
    (noRow large τ bound ok pos size (small.trans hp) h (fun i g => hit ⟨i,g.symm⟩))
    (noneActive large τ bound ok pos size (small.trans hp) h (fun i g => hit ⟨i,g.symm⟩)) R proof
  simp only [AxisProduct.program]
  rw [dif_neg hit]


end QIso.LayerBill

