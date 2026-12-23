import Quasigroup.FibreReadProvider

/-! For each successful position comparison, solve only on the joint image. The kernel and degree estimates refer to this image even if the preimage group has very large order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open FibreArchive FibreAction FibreScale FibreMeter KnownBoard PrimeCuts Carry
variable [Finite O] [Finite G]
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    {D : Call V 3 b O} (U : Origin D Q w i j e n k)
namespace Provider
variable (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    {R : Rows D G} (B : Support R.π n k)

def joint {J : V.Strip 3} (s : Slice R J) :
    Access (s.Joint U) (enlarge n ε) c (tune ε) :=
  FibreScale.access p.w p.top p.p (R.π.comp (s.project U))
    ((B.bound.add (s.project U) p.w.core.big (s.kernel U p.w.core.big)).paid (by decide))
    p.law (s.board U B.A) (s.based U B.A B.based)
    ((s.degree U B.A size).trans
      ((Nat.add_le_add_right B.width n).trans (degree_plus p.w p.top)))

def single (g : G) (L : List G) (J K : V.Strip 3) :
    Answer (fun y => y ∈ coset g (groupOf L) ∧ R.table.edge J K y)
      (enlarge n ε+4) (enlarge n ε) c (tune ε) :=
  edge R J K (p.access B) (p.positions V size) g L
    (fun s => s.answer U (p.joint U size B s) (p.room size))

def item : Item G (V.Strip 3) (V.Strip 3) (inner n c ε) := fun g L J K =>
  let t := p.single U size B g L J K
  ⟨t.state,t.spent,t.paid.trans (row_price p.w)⟩

theorem valid : R.table.Sound (erase (p.item U size B)) :=
  fun g L J K => (p.single U size B g L J K).correct

end Provider

end QIso.FibreRead

