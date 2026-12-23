import Quasigroup.BatchRootGate

/-! One tuple of proposed root images. Add a bit for membership in the requested old-plus-batch row, distinct from membership in its generated subtable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

def stamp (V : Family P) (M : Side α D) (i : V.Names) (x : α) : D × Bool :=
  (M.ink x,decide (x ∈ part V i))

omit [Fintype α] in
theorem same (x y : α) : stamp V M i x = stamp V N j y ↔
    M.ink x = N.ink y ∧ (x ∈ part V i ↔ y ∈ part V j) := by
  simp only [stamp,Prod.mk.injEq,decide_eq_decide]

include m in
theorem slot_bound : Nat.card (Slots V M i × Slots V M i) ≤ limit n ε := by
  apply m.square
  rw [Slots,Nat.card_sum]
  have p : Nat.card (Root V) ≤ n :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans m.size
  have r : Nat.card ↥(roots V M i) ≤ n :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans m.size
  exact Nat.add_le_add p (r.trans (by have := m.big; nlinarith))

variable (s : State G) (r : Choice V M i)

def compare :=
  (initial U M i s).solve M.tab N.tab a m
    (source V M i) (target V M i r) (slot_bound (V := V) (ε := ε) M i m)
    m.size (stamp V M i) (stamp V N j)

def trial := compare U M N i j a m (gate U i j a m s).state r

abbrev Accept (g : G) (f : α → α) :=
  BatchWalk.Track.Good M.tab N.tab (source V M i) (target V M i r)
    (stamp V M i) (stamp V N j) (initial U M i (gate U i j a m s).state) g f

theorem trial_read (g : G) (f : α → α) :
    (trial U M N i j a m s r).data.Reads g f ↔ Accept U M N i j a m s r g f :=
  BatchWalk.Track.solve_iff _ _ _ _ _ _ _ _ _ _ _ _ _

theorem trial_iff (g : G) : Has (trial U M N i j a m s r).data.out g ↔
    ∃ f, Accept U M N i j a m s r g f :=
  BatchWalk.Track.result _ _ _ _ _ _ _ _ _ _ _ id _
end QIso.BatchRoot

