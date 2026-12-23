import Quasigroup.PointCodeCompare
import Quasigroup.PointCodeEvent
import Quasigroup.TallyRoot

/-! The data for an entire sweep consists of the stored source tables. During a sweep only the proof relating them to the current actions needs to change. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

open Grow Sweep
variable {A B A' B' I J : Set α} {U W : Finset α} {r : Perm α} {L : List (Perm α)}
    {P Q : Table α}

open KnownSweep
variable (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    {X Y : Type u}
set_option maxHeartbeats 4400000

structure Packet (D : Run (Perm α) A B) (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  data : Data α l
  valid : Ready D data n c ε

namespace Packet
variable {D : Run (Perm α) A B} (h : Packet D l n c ε)

include h in
theorem paid : Allocation l n c ε D.out := h.valid.accounts.forget

def cast (e : A = A') (f : B = B') : Packet (D.changeSets e f) l n c ε :=
  ⟨h.data,h.valid.cast e f⟩

def attach {x y : α} (hx : x ∉ A) (hy : y ∉ B) (win : Window n c ε) :
    Packet (D.attach hx hy) l n c ε :=
  ⟨h.data,h.valid.attach hx hy win⟩

def seed (win : Window n c ε) (x y : α) : Packet (Sweep.start x y) [] n c ε := by
  let a : Enabled (Sweep.start x y) [] n c ε :=
    KnownSweep.based _ (Funded.minimal win) (Tally.singleton x y)
  refine ⟨empty α,a.faithful,fun g L e => FundedBy.initial (a.paid g L e),
    ∅,∅,Set.Subset.rfl,Set.empty_subset _,fun _ _ => Set.image_empty _,?_⟩
  exact fun _ _ _ q => q.elim

end Packet

variable {H : Stage P} {K : Stage Q}
    (o : Sheet H K) (cert : Record o l (Follow.price n (tableZ n ε)))

include law count room cert in
theorem paid :
    Accounts (Run.fromSheet o).out cert.data n c ε := by
  have v : H.level ≤ Real.logb 2 n :=
    logCount_mono ((Finset.card_le_univ H.S).trans count)
  intro g L e
  let a : Hit o := ⟨g,L,e⟩
  obtain ⟨D,cap,enc⟩ := cert.good.run a
  refine ⟨D,joint_order a D v room,?_,enc⟩
  rw [KnownBoard.allowance_eq]
  exact Carry.mass a law.permutation.price (PrimeBridge.linear law.classicalGroups.primitive)
    law.outer law.permutation D cap v (by positivity)

def load : Packet (Run.fromSheet o) l n c ε := by
  refine ⟨cert.data,?_,paid law count room o cert,↑H.S,↑K.S,cert.good.localizes,
    Set.Subset.rfl,?_,fun _ _ _ _ => rfl⟩
  · intro f g r s e
    ext x
    by_cases h : x ∈ H.S
    · exact congrArg Subtype.val (e ⟨x,h⟩)
    exact o.data.tight ((Run.raw _ _).mp r) ((Run.raw _ _).mp s) _ h
  exact fun f h => (o.check f ⟨f,(Run.raw _ _).mp h,fun _ _ => rfl⟩).range

end QIso.PointCode

