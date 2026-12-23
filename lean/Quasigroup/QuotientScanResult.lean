import Quasigroup.QuotientScanSelected

/-! Return the original lists together with a small permutation action of their generated subgroup. The kernel equation uses that exact subgroup, without transporting the generators. -/
set_option autoImplicit false
namespace QIso.QuotientScan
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
include r law gen mass base deg


structure Result (G : Type u) [Group G] where
  lists : List G × List G
  data : Data (groupOf lists.2)

abbrev Result.J (Z : Result G) : Subgroup G := groupOf Z.lists.2

def compile (d z L : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m) : Result G :=
  let R := (bank D A S gen O d z r law mass).get
  let Z := search D A S O U m R (2^(2*L*d^2/z))
  ⟨Z,together D R O (groupOf Z.2) (can_project r law D A S gen mass O U m base deg)⟩

theorem lists :
    (compile D A S gen O U m d z L r law mass base deg).lists =
      RootScan.compute D A S gen O.entries U m d z L r law mass :=
  search_eq r law D A S gen mass O U m

theorem compiled :
    let Z := compile D A S gen O U m d z L r law mass base deg
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (∀ i, groupOf (RowScan.lists planner D A S gen d z r law mass i) = (E i).cut.domain) ∧
      (∀ i, 2^(RowScan.lists planner D A S gen d z r law mass i).length ≤ Nat.card (D i).X) ∧
      let J := Isolation.joint (projections D E)
      Complete J J.index Z.lists ∧ J.index ≤ 2^(2*L*d^2/z) ∧
      Z.data.view.ker.map Z.J.subtype = actual D E ∧
      Z.data.points.length ≤ L*d ∧ Nat.card Z.data.X ≤ 2^(L*d) := by
  let R := (bank D A S gen O d z r law mass).get
  let Z := search D A S O U m R (2^(2*L*d^2/z))
  obtain ⟨E,h,q,n⟩ := selected r law D A S gen mass O U m base deg
  have e : groupOf Z.2 = Isolation.joint (projections D E) := q.2.2.1
  have k := can_project r law D A S gen mass O U m base deg
  obtain ⟨v,b⟩ := bounds D R E h O _ k
  dsimp only
  rw [←bank_list r law D A S gen mass O]
  exact ⟨E,fun i => (h i).group,fun i => (h i).length,q,n,exact_kernel D R E h O _ k e,
    v.trans (dimensions mass),b.trans mass⟩

end QIso.QuotientScan

