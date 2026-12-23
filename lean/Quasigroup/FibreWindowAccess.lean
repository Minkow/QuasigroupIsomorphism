import Quasigroup.FibreWindowIndex
import Quasigroup.FibreWindowPaid
import Quasigroup.FibreWindowFaithful
import Quasigroup.FibreWindowScale
import Quasigroup.FibreReadProvider
import Quasigroup.FibreMeterRange

/-! Use the original model twice. The root lift uses the faithful quotient display. The matrix pivot uses just the original base restricted to the actual image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

def palette {G : Type u} [Group G] (B : BatchWalk.Access G (enlarge n ε) c (tune ε))
    (b : ℕ) (hb : b ≤ NameBoard.limit (enlarge n ε) (tune ε)) :
    Colors G (inner n c ε) b where
  ask _ _ _ K D x y :=
    let u := BatchBook.colors B p.w.lifted K D x y
    ⟨u.state,u.weight,u.paid.trans (discount p.w)⟩
  ok _ _ _ K D h e x y := BatchBook.colors_ok B p.w.lifted K D x y h (e.trans hb)

abbrev depth (n : ℕ) (ε : ℝ) := limit (tableZ n ε)

def windowColors (i : FibreWindow.Index V.Names (depth n ε)) :
    Colors (S.Over i.val) (inner n c ε) (NameBoard.limit (enlarge n ε) (tune ε)) := by
  let b := board S i.val A.A.base A.A.aux
  have h := faithful S i.val A.A.base A.A.aux A.A.based (from_chart A.A.aux C.D f A.A.detects)
  have g : A.A.base.degree + A.A.aux.degree ≤ A.A.width :=
    Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  have w : b.degree ≤ enlarge n ε :=
    (degree S i.val A.A.base A.A.aux).trans (g.trans (A.paid.trans (FibreScale.degree p.w p.top)))
  have u := paid S i.val C.σ (initial p.w size room C) p.w.core.big (FibreSlot.cap t f)
    (i.property.trans (root_room p.w))
  exact palette p (FibreScale.access p.w p.top p.p _ u p.law b h w) _ le_rfl

def pivotColors :
    Colors C.proj.range (inner n c ε) (profile p.w k).slots := by
  let u := (FibreScale.image p.w size room C).paid (by decide)
  let b := A.A.base.pull C.proj.range.subtype
  have h : b.Based := viewed A.A
  have w : b.degree ≤ enlarge n ε := FibreScale.fits p.w p.top C A
  exact palette p (FibreScale.access p.w p.top p.p _ u p.law b h w) _ (slots p.w p.top)

end QIso.FibreWindow

