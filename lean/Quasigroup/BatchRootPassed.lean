import Quasigroup.BatchRootTrial
import Quasigroup.BatchRootSend

/-! The marked membership bit ensures that no assigned root lands outside the intended row. Agreement on the old points prevents a nonroot element from being moved into the old table. -/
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
variable {U M N i j a m} {r : Choice V M i} {g : G} {f : α → α}
  (ok : Accept U M N i j a m s r g f)

namespace Accept
include ok

theorem allowed : Has s g ∧ U.names.ρ g i = j :=
  (gate_iff U i j a m s g).mp ok.1.choose

theorem old (x : Root V) : f x.val = (U.old g x).val := (ok.1.choose_spec (.inl x)).symm

theorem atRoot (x : ↥(roots V M i)) : f x.val = r x := (ok.1.choose_spec (.inr x)).symm

theorem color (x : α) (p : x ∈ M.tab.gen (part V i)) :
    M.ink x = N.ink (f x) ∧ (x ∈ part V i ↔ f x ∈ part V j) := by
  have u := ok.2.2
  rw [span] at u
  exact (same M N i j x (f x)).mp (u p)

theorem patch : Patch U i j g f := by
  refine ⟨ok.allowed.2,ok.old,fun x p => (ok.color x (M.tab.seed _ p)).2.mp p,?_⟩
  have t := ok.2.1.bij.injOn
  rw [span] at t
  exact t.mono (M.tab.seed _)

def send (w : Display U) := ok.patch.send w

theorem good (w : Display U) : Good U M N i j g (ok.send w) := by
  have im : f '' part V i = ok.send w '' part V i :=
    Set.image_congr (fun x p => (ok.patch.agrees w x p).symm)
  exact ⟨ok.allowed.2,ok.patch.compatible w,f,
    transfer ok.2.1 (span V M i).symm im,fun x p => (ok.patch.agrees w x p).symm,
    (Side.eq _ _ _ _).mpr (fun x p => (ok.color x p).1)⟩

end Accept
end QIso.BatchRoot

