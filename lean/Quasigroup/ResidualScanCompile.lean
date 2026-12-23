import Quasigroup.ResidualScanSeparated

/-! The residual application needs only the quotient, not a new derived series or a recursive call to the position solver. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

variable (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y)
    {m : ℕ} (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)

include P distinct old size in
theorem compile_ok (S : List G) (gen : groupOf S = ⊤) :
    Separated D (QuotientScan.compile D A S gen O U m d z L r law mass base deg) d z L := by
  let Z := QuotientScan.compile D A S gen O U m d z L r law mass base deg
  obtain ⟨E,_,_,w,k,same,h,j⟩ := QuotientScan.compiled r law D A S gen mass O U m base deg
  have v : Z.J = Isolation.joint (projections D E) := w.2.2.1
  have t := feasible E mass distinct old size P.order P.high P.separation P.ratio
  have a := KernelScan.align v Z.data (PrimeCuts.map D E) same (flat_sur _ t.result.onto)
  have u := transfer v Z.data.view.ker (PrimeCuts.map D E).ker same t.soluble
  have q : Z.J.index ≤ 2^(2*L*d^2/z) := (congrArg Subgroup.index v).trans_le k
  have p : Complete Z.J Z.J.index Z.lists := by
    exact (congrArg (fun H : Subgroup G => Complete H H.index Z.lists) v).mpr w
  exact ⟨p,q,h,j,u,E,v,a⟩

end QIso.ResidualScan

