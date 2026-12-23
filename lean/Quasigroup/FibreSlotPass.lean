import Quasigroup.FibreSlotMatch
import Quasigroup.FibreArchivePass
import Quasigroup.FibreArchiveSplit

/-! The selected pair of positions can be followed from the original action down every branch. Keep the universal implication, including pairs of trivial factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv FibreArchive
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 18500

def Tracks (p : Source D C) := ∀ x i j, Match D.D (p.B.incl x) i j →
  Match C.D (p.B.proj x) i j

theorem start (C : Call V a b O) : Tracks (Source.start C) := fun _ _ _ e => e

variable {p : Source D C} (t : Tracks p)
include t

theorem first (e : C.BasePass) : Tracks (p.first e) :=
  fun x i j h => induced (D := C.D) (B := e.s.smaller) e.s.W.subtype
    (fun i => MonoidHom.id (C.K i)) (fun _ => rfl) e.s.inj (t x.val i j h)

theorem axis (e : C.UnaryPass) : Tracks (p.axis e) :=
  fun x i j h => induced (D := C.D) (B := e.s.smaller) e.s.W.subtype
    C.A.emb (fun _ => rfl) e.s.inj (t x.val i j h)

variable (s : C.Split)

theorem coarse (l : BatchProbe.Lift s) : Tracks (p.coarse s l) :=
  fun x i j h => above s.L (t x i j h)

theorem fine (y : C.H) (h : s.top.ok (s.q y)) : Tracks (p.fine s y h) :=
  fun x i j m => induced (D := C.D) (B := s.L.fine (s.L.result C.B))
    (s.L.preimage C.B).subtype (incl C.K) (fun _ => rfl)
    (fun _ => Subtype.val_injective) (t x.val i j m)

end QIso.FibreSlot

