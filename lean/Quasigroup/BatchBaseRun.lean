import Quasigroup.BatchBaseStart
import Quasigroup.FibreActionBase
import Quasigroup.FibreLedgerReserve
import Quasigroup.FibreReadService

/-! Pass the chosen comparison and the exact source generators to the remaining gluing procedure. The recursive driver uses the stored singleton generators. Both projections use the original rows. The terminal data are still supplied by choice. Every color call uses the carried joint model. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : FibreScale.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))
variable {r : ℕ} (u : NameSeed.Combined A B (a.gate b o) r n) 
    (small : BatchSeed.Cap A.part k) (top : k ≤ PrimeCuts.tableZ n ε ^ 6)
    (ink : Ink δ) (lim : Fintype.card α ≤ 2^l)

variable (i : α → δ) (j : β → δ)

structure Bill (small : BatchSeed.Cap A.part k) (lim : Fintype.card α ≤ 2^l)
    (ink : Ink δ) (i : α → δ) (j : β → δ) (n c : ℕ) (ε : ℝ) where
  trace : Outline.Run ink i j A B (a.gate b o) small lim
  amount : ℕ
  paid : (amount:ℝ) ≤ BatchKeys.price n c ε + NameBoard.budget n (BatchFee.step c) ε

def plan (scope : l ≤ costLog n) : Bill a b o small lim ink i j n c ε := by
  let q := compare a b o w.toReady law ambient room t u small top ink j i
  cases e : q.state with
  | none =>
    refine ⟨⟨u.p,1,.no,.unavailable (empty a b o u.p ink i j q e)⟩,q.cost,?_⟩
    exact q.paid.trans (le_add_of_nonneg_right (by unfold NameBoard.budget; positivity))
  | some y =>
    obtain ⟨⟨g,f⟩,L⟩ := y
    have ok := present a b o u.p ink i j q g f L e
    have base : Fintype.card α ≤ n := by
      simpa only [Nat.card_eq_fintype_card] using carrier a ambient
    let B := FibreAction.board a b o u.p
    have faith : B.Based := FibreAction.faithful a b o u.p
    have width : B.degree ≤ n+n^2 := FibreAction.degree a b o u.p w.toReady ambient room
    have order := (model a b o u.p law ambient room t).order w.toReady
    let sourceModel : FibreRead.Provider u.p.GroupOf n k c ε :=
      ⟨w,top,_,model a b o u.p law ambient room t,law⟩
    let drive := sourceModel.service (T := u.p.base.single (Outline.source ink i))
      (FibreRead.first u.p.base Q ink i j u.p.origin small lim f base) base scope
    let z := FibreEntry.execute u.p.base Q ink i j u.p.origin small lim f L ok.2 w.core.big base
      B faith width drive
    have counted : z.calls.sum ≤ FibrePrice.count n k :=
      FibreEntry.scans u.p.base Q ink i j u.p.origin small lim f L ok.2 w.core.big base order
        B faith width drive
    have tables : z.cost ≤ (FibrePrice.scale n k)^66 :=
      FibreLedger.tables u.p.base Q ink i j u.p.origin small lim f L ok.2 w.core.big base
        order B faith width drive (q.short _ _ e)
    have links := FibreScale.links u.p.base Q ink i j u.p.origin small lim f L ok.2
      w.core.big base B faith width drive
    refine ⟨⟨u.p,_,_,.run ok.1 z.run⟩,q.cost+(z.calls.sum*FibrePrice.per n k+z.cost+z.links),?_⟩
    rw [Nat.cast_add]
    exact add_le_add q.paid (FibreScale.reserve w top counted tables links)

end QIso.BatchBase

