import Quasigroup.SparseRotationExact
import Quasigroup.PhaseScanTotal

/-! An executable complete test for a proposed transporter, using only the input action and two colors per position. Both the caller and the test are free of abstract character data. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Short Shifts PhaseScan FlagScan
attribute [local instance] PhaseScan.residueOrder
universe u v w t r
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 720000

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r

def compareAt (S : List G) (B : Deck X) (f h : X → Z) (g : G) (a : Key X n) : Bool :=
  let (b,t) := transport B S g a
  let u := report S a f
  let v := report S b h
  decide (u.1 = v.1 ∧ (u.1.isSome = true → v.2 = u.2 + t))

def check (n : ℕ) [NeZero n] (B : Deck X) (S : List G) (f h : X → Z) (g : G) :=
  (keys n B S).all (compareAt S B f h g)

theorem check_iff [Finite A] [Module (ZMod n) A] (f h : X → Z) (g : G) :
    check n B S f h g = true ↔ ∀ x, f x = h (g • x) := by
  rw [check,List.all_eq_true,←equivalent (n := n) (B := B) r]
  have e (a : Index n B S) : compareAt S B f h g a.val = true ↔
      (paint n B S f).label a = (paint n B S h).label ((action r n B).perm g a) ∧
       ((paint n B S f).live a → (paint n B S h).time ((action r n B).perm g a) =
          (paint n B S f).time a + (action r n B).offset g a) := decide_eq_true_iff
  constructor
  · intro p
    exact ⟨fun a => ((e a).mp (p _ a.property)).1,fun a => ((e a).mp (p _ a.property)).2⟩
  · rintro ⟨u,v⟩ a m
    exact (e ⟨a,m⟩).mpr ⟨u _,v _⟩

end QIso.SparseRotation

