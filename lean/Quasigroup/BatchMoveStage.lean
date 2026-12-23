import Quasigroup.BatchMovePlan

/-! Only after a successful, witnessed comparison do we form the remaining gluing problem. The choice in this definition refers solely to the solution of that later problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMove
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {α β δ : Type u} {P : Table α} {Q : Table β}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open Geometry Outline
variable [Fintype α] [Fintype β] {V W : Type u} [Add V] [Add W]
    {A : Profile P V} {B : Profile Q W} {D : Gate A.Root B.Root}
    {l r : ℕ} (ink : Follow.Ink δ) (i : α → δ) (j : β → δ)
    (p : Plan A B D)
variable [Finite V] (small : BatchSeed.Cap A.part k) (lim : Fintype.card α ≤ 2^l)

abbrev Decision (n c : ℕ) (ε : ℝ) :=
  BatchAll.Pick p.base (left ink i P) (right ink j Q p.origin) n c ε

def finish (s : Decision ink i j p n c ε) : Outline.Run ink i j A B D small lim := by
  cases s with
  | denied fail =>
    exact ⟨p,1,.no,.unavailable (fun ⟨g,h⟩ => fail ⟨g,(available ink i j p g).mpr h⟩)⟩
  | found g h =>
    have t := (valid ink i j p g h.perm).mp h.ok
    let u := (p.base.entry (Outline.source ink i) Q (Outline.target ink j) p.origin
      small lim (le_refl 3) h.perm).solve
    exact ⟨p,_,_,.run t u.choose_spec.choose_spec⟩

theorem same_plan (s : Decision ink i j p n c ε) :
    (finish ink i j p small lim s).p = p := by cases s <;> rfl

structure Bill (ink : Follow.Ink δ) (i : α → δ) (j : β → δ)
    (p : Plan A B D) (small : BatchSeed.Cap A.part k) (lim : Fintype.card α ≤ 2^l)
    (n c : ℕ) (ε : ℝ) where
  trace : Outline.Run ink i j A B D small lim
  fixed : trace.p = p
  cost : ℕ
  price : (cost:ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε + n * fee n (BatchFee.step c) ε

def use (h : NameSeed.Combined A B D r n) (w : NameBoard.Ready n c ε)
    (top : k ≤ tableZ n ε ^ 6) (m : BatchWalk.Room α n)
    (a : BatchWalk.Access h.p.GroupOf n c ε)
    (sizeG : Nat.card h.p.GroupOf ≤ 2^(6*costLog n*costLog n)) :
    Bill ink i j h.p small lim n c ε :=
  let u := BatchAll.select h.p.base (left ink i P) (right ink j Q h.p.origin) a m
    (display h.p) w top h.keys sizeG h.all (BatchAll.source _ rfl small)
  ⟨finish ink i j h.p small lim u.choice,same_plan ink i j h.p small lim u.choice,u.spent,u.paid⟩

end QIso.BatchMove

