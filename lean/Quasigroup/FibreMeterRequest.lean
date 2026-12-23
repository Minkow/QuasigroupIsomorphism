import Quasigroup.FibreMeterWalk
import Quasigroup.FibreMeterBound

/-! Issue a single paid request to the two services, returning its exact projected coset. The receipt includes both setup and the recursive search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
open Family FibreAction FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
  {a n k : ℕ} {b : V.Names → ℝ} {C : Call V a b O} {X : Type u}
  {i : Mode} {l : Limits} {r : Rate} (t : Input C X n k) (A : Display C)

structure Request (C : Call V a b O) (i : Mode) (l : Limits) (r : Rate) where
  cap : l.Bounds C.G (Index V a i) (Index V a i)
  item : Item C.G (Index V a i) (Index V a i) r
  ok : (graph C i).Sound (erase item)
  colors : Colors C.G r l.slots

structure Receipt (C : Call V a b O) (i : Mode) (l : Limits) (r : Rate)
    extends FibreLeaf.Small (projected C i) where
  spent : ℕ
  paid : (spent:ℝ) ≤ price l r

namespace Request
variable (q : Request C i l r)

def run : Receipt C i l r := by
  let T := shorten A.base q.item
  let B := cache T (keys t)
  have h : (graph C i).Sound (erase T) :=
    Matrix.retained A.base (erase q.item) A.based q.ok
  let u := walk T (keys t) h q.colors A.base A.based (supported t i) B
  let z := Matrix.solve (erase T) h q.cap q.colors.palette (keys t) (member A.base)
    (member_iff A.base A.based) (supported t i)
  have e : u.run = z.run := same T (keys t) h q.cap q.colors A.base A.based (supported t i) B
  refine ⟨⟨reduce A.base u.run.answer,?_,small _ A.based _⟩,
    B.cost + u.total,charge T (keys t) B u q.cap ?_⟩
  · rw [e]
    exact fun g => (criterion t i g).symm.trans ((z.correct g).trans
      (Soluble.shrink_eq (member_iff A.base A.based) _ _).symm)
  rw [e]
  exact z.small

end Request

end QIso.FibreMeter

