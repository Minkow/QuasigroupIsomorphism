import Quasigroup.FibreScaleMass
import Quasigroup.FibreScalePull
import Quasigroup.WideBoardAccess

/-! A map into the original model suffices. The matrix membership test is the original test composed with that map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open Carry WideBoard
variable {G O : Type u} [Group G] [Group O] [Finite G] [Finite O] {l : List Axis.{u}}
    (w : Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (p : WideBoard.Model O l n c ε)

structure Paid (π : G →* O) (n k : ℕ) : Prop where
  size : bits π.ker ≤ 8*((k:ℝ)+1)*(costLog n:ℝ)^2
  mass : xi π.ker ≤ 8*((k:ℝ)+1)*(costLog n:ℝ)

variable (π : G →* O) (q : Paid π n k)

def model : WideBoard.Model G l (enlarge n ε) c (tune ε) where
  cover := p.cover.pull π
  size := (pull_size p.cover π).trans ((add_le_add q.size p.size).trans (order w top))
  mass := (pull_mass p.cover π).trans ((add_le_add q.mass p.mass).trans (mass w top))
  probe g := p.probe (π g)
  test g t := p.test (π g) t
  room := p.room.trans (mul_le_mul_of_nonneg_left (higher w) (by norm_num))

open FibreAction
variable (law : KnownBoard.Laws.{u} c) (A : Board G) (h : A.Based)
    (e : A.degree ≤ enlarge n ε)

def access : BatchWalk.Access G (enlarge n ε) c (tune ε) := by
  letI := A.action
  have u : Nat.card A.X ≤ enlarge n ε + (enlarge n ε)^2 := e.trans (Nat.le_add_right _ _)
  exact (model w top p π q).access w.lifted law A.labels.entries (A.base h)
    u ((alphabet_size A.labels).trans_le u)

end QIso.FibreScale

