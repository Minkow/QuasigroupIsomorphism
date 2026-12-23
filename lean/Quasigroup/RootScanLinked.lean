import Quasigroup.RootScanAfter

/-! The same local cuts certify the lists, read count, separating series, and correctness of the continuation. In particular, no existential cut is fixed before generating the lists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
open Isolation
open Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies
variable {B H : ℕ} (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (P : Parameters c d z L B)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I) (all : ∀ i, i ∈ order) (unique : order.Nodup)
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y) (m : ℕ)
    (T : Board G) (size : Nat.card G ≤ 2^(B*d^2))
variable (E : ∀ i, (D i).Answer (rankCut d z)) {W : ℕ} {Q : Finset ℕ}
    (F : Program D E T U (trimList U m S) m (L := L) (A := B) W Q)

def Linked (B H : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) : Prop :=
  let m := 2^(H*d)
  let n := 2^(2*L*d^2/z)
  let Z := compute D A S gen order U m d z L r law mass
  ∃ (E : ∀ i, (D i).Answer (rankCut d z))
      (F : Program D E T U (trimList U m S) m (L := L) (A := B) (scale L H)
        (Nat.card G).primeFactors),
    let J := joint (projections D E)
    (∀ i, groupOf (RowScan.lists planner D A S gen d z r law mass i) = (E i).cut.domain) ∧
    Complete J J.index Z ∧ J.index ≤ n ∧
    Z = F.split.lists ∧
    reads D A S gen order U m d z L r law mass ≤
      readBudget (L*d) (B*d^2) (B*d^2) U.length m S.length J.index ∧
    After D S U m T E F

include r law all unique gen mass P size
theorem linked (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ 2^(H*d)) (boardSize : T.degree ≤ 2^(H*d))
    (distinct : Function.Injective (fun i => (D i).p))
    (sol : IsSolvable (start D)) (win : Space d z L B (scale L H)) :
    Linked D A S gen order U T B H r law mass := by
  obtain ⟨E,e,s⟩ := RowScan.available planner r law D A S gen mass
  obtain ⟨F,h,_⟩ := on_lists D P E T U S mass base deg gen boardSize distinct sol size win
  obtain ⟨t,b,w⟩ := metered D A r law P S gen mass order all unique U _ T size E e s F
  letI : ∀ i, DecidableEq (D i).V := fun i => (A i).dec
  have v := SmallMove.cross_exact U _ S base deg gen
    (RowScan.asks planner r law D A S gen mass order E e all) t
  exact ⟨E,F,e,v,t,b,w,after D P S mass U _ T E F h⟩

end QIso.RootScan

