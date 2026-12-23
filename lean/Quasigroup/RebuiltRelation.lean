import Quasigroup.KnownSweepSeed
import Quasigroup.TallyEvent
import Quasigroup.BatchVisitRate

/-! A child may have a different coset presentation. Equal feasible sets and transfer of the cover certificate suffice at a fork. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000

structure Replaces (u v : View D Q) : Prop where
  same : u.live = v.live
  transfer : ∀ {l : List Axis.{u}} {b : ℝ} {d : PointCode.Data α l},
    PointCode.Saved v.sheet d b → PointCode.Saved u.sheet d b

omit [Fintype α] in
theorem Replaces.refl (v : View D Q) : Replaces v v := ⟨rfl,fun x => x⟩

structure Item (D : Config P) (Q : Table α) (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  view : View D Q
  book : Book α l n c ε
  inner : ℕ
  names : BatchVisit.Charge n c ε

namespace Item

def charge (a : Item D Q l n c ε) :=
  1 + a.book.tries + a.book.calls.length + a.inner

def Fits (a : Item D Q l n c ε) (t : Tally.Item D Q) :=
  Replaces a.view t.value ∧
    (t.charge ≤ Tally.load n (tableZ n ε) → a.charge ≤ Tally.load n (tableZ n ε))

def plain (v : View D Q) (m : ℕ) : Item D Q l n c ε := ⟨v,Book.empty,m,BatchVisit.empty⟩

theorem fits_plain (v : View D Q) (m : ℕ) :
    Fits (plain (l := l) (n := n) (c := c) (ε := ε) v m) (Tally.Item.compare v m) :=
  ⟨.refl _,fun h => h⟩

end Item

end QIso.Rebuilt

