import Quasigroup.BatchRootPatch
import Quasigroup.BatchRootImage

/-! A compatible whole-carrier permutation can be recovered by scanning the two pieces. The inverse is read from the same table of pairs. -/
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

variable [Fintype α] {U : Family.Base V G} {i j : V.Names} {g : G} {f : α → α}

namespace Patch
variable (h : Patch U i j g f) (w : Display U)

def send : Perm α := NameCache.freeze
  (Equiv.ofBijective (mix w i g f) (Finite.injective_iff_bijective.mp (h.injective w)))

theorem agrees (x : α) (p : x ∈ part V i) : h.send w x = f x := by
  rw [send,NameCache.freeze_eq]
  exact if_pos p

theorem compatible : U.Compatible g (h.send w) := by
  constructor
  · intro x
    by_cases p : x ∈ part V i
    · rw [h.agrees w x p]
      exact h.label p
    rw [send,NameCache.freeze_eq]
    change V.label (mix w i g f x) = _
    rw [mix,if_neg p]
    exact (w.valid g).move x
  intro x
  exact (h.agrees w _ (V.old _ ((V.at_zero _).mp x.property))).trans (h.old x)

include h w in
theorem maps : f '' part V i = part V j := by
  have a : f '' part V i = h.send w '' part V i :=
    Set.image_congr (fun x p => (h.agrees w x p).symm)
  rw [a,part,(h.compatible w).maps,h.name]
end Patch
end QIso.BatchRoot

