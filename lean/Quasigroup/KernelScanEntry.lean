import Quasigroup.KernelScanBridge

/-! From local actions to the restricted subgroup and every term to remove. A single choice of structural witnesses certifies the domain, the kernel, and the length of the computed series. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (O : Deck I)
open Isolation
open RootScan
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)
variable [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
open QuotientScan Separation
variable {B : ℕ} (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (sol : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
include r law gen mass base deg P distinct sol size

structure Output (G : Type u) [Group G] where
  cut : QuotientScan.Result G
  files : Files cut.J

def solve (d z L B : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m) : Output G :=
  let Z := QuotientScan.compile D A S gen O U m d z L r law mass base deg
  ⟨Z,run U m (2^(L*d)) (B*d^2) Z⟩

theorem solved :
    let R := solve D A S gen O U m d z L B r law mass base deg
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      let J := Isolation.joint (projections D E)
      Complete J J.index R.cut.lists ∧ J.index ≤ 2^(2*L*d^2/z) ∧
      R.cut.data.points.length ≤ L*d ∧ Nat.card R.cut.data.X ≤ 2^(L*d) ∧
      (groupOf R.files.kernel).map R.cut.J.subtype = actual D E ∧
      Verified R.cut R.files (B*d^2) (PrimeCuts.length D E (allowance B z))
        (Nat.card G).primeFactors ∧
      9^R.files.rows.length ≤ recursion L B z := by
  obtain ⟨E,_,_,q,w,k,x,n⟩ := compiled r law D A S gen mass O U m base deg
  let Z := QuotientScan.compile D A S gen O U m d z L r law mass base deg
  obtain ⟨h,a⟩ := series_bound D mass U m base deg P distinct sol size E Z q.2.2.1 k n
  exact ⟨E,q,w,x,n,(congrArg (Subgroup.map Z.J.subtype) h.correct.whole).trans k,h,a⟩

end QIso.KernelScan

