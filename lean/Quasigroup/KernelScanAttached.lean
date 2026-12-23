import Quasigroup.KernelScanEntry
import Quasigroup.KernelScanAlign
import Quasigroup.RootScanLinked

/-! Synchronize the continuation with the returned lists and every term of the computed series. The quotient isomorphism is a proof witness, not an operation of the scan. -/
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
open Carry Wiring ExplicitPosition Schreier Glue Shifts Wiring.Copies
variable {H : ℕ} (T : Board G) (degG : Nat.card Y ≤ 2^(H*d))
    (bs : T.degree ≤ 2^(H*d)) (win : Space d z L B (scale L H))

def Attached (d z L B H : ℕ) (R : KernelScan.Output G) : Prop :=
  let m := 2^(H*d)
  ∃ (E : ∀ i, (D i).Answer (rankCut d z))
    (F : Program D E T U (trimList U m S) m (L := L) (A := B) (scale L H)
        (Nat.card G).primeFactors),
    let J := Isolation.joint (projections D E)
    ∃ v : R.cut.J = J,
      Complete J J.index R.cut.lists ∧ J.index ≤ 2^(2*L*d^2/z) ∧
      R.cut.lists = F.split.lists ∧ After D S U m T E F ∧
      Verified R.cut R.files (B*d^2) (PrimeCuts.length D E (allowance B z))
        (Nat.card G).primeFactors ∧
      9^R.files.rows.length ≤ recursion L B z ∧
      (∃ e : R.cut.data.view.range ≃* (∀ i : rows D E, component D E i.1 i.2),
        ∀ x : R.cut.J, e (R.cut.data.view.rangeRestrict x) =
          PrimeCuts.map D E (inclusion v.le x)) ∧
      ∀ i, (groupOf (term R.files.rows i)).map R.cut.J.subtype =
        (derived (removed (PrimeCuts.map D E) (B*d^2)) i).map J.subtype

include r law gen mass base degG bs P win distinct sol size
theorem attached :
    Attached D S U T d z L B H
      (solve D A S gen O U (2^(H*d)) d z L B r law mass base degG) := by
  let Z := QuotientScan.compile D A S gen O U (2^(H*d)) d z L r law mass base degG
  obtain ⟨E,e,s,q,w,k,_,n⟩ := compiled r law D A S gen mass O U _ base degG
  obtain ⟨F,h,_⟩ := on_lists D P E T U S mass base degG gen bs distinct sol size win
  obtain ⟨_,eq,_⟩ := RootScan.metered D A r law P S gen mass O.entries O.all O.once U _
    T size E e s F
  have aft := RootScan.after D P S mass U _ T E F h
  have v : Z.J = Isolation.joint (projections D E) := q.2.2.1
  obtain ⟨g,a⟩ := series_bound D mass U _ base degG P distinct sol size E Z v k n
  have c := align v Z.data (PrimeCuts.map D E) k aft.sur
  exact ⟨E,F,v,q,w,(QuotientScan.lists r law D A S gen mass O U _ base degG).trans eq,
    aft,g,a,c,valid_removed v Z.data (PrimeCuts.map D E) k g.correct⟩

end QIso.KernelScan

