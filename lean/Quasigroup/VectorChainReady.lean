import Quasigroup.VectorChainAccess
import Quasigroup.KernelScanEntry

/-! The traversal needs the returned lists, the order budget and the derived series. It does not require selecting an isomorphism of the quotient with a direct product. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}

abbrev kernel (Z : KernelScan.Output G) (b : ℕ) :=
  removed Z.cut.data.view.rangeRestrict b

structure Ready (Z : KernelScan.Output G) (b r p : ℕ) : Prop where
  split : Complete Z.cut.J r Z.cut.lists
  valid : KernelScan.Valid (kernel Z b) b Z.files.rows
  factor : 9^Z.files.rows.length ≤ p

omit [Finite G] in
theorem prepared {Q : Finset ℕ} (c : Complete J J.index Z.cut.lists) (bound : J.index ≤ r)
    (a : KernelScan.Verified Z.cut Z.files b t Q) (len : 9^Z.files.rows.length ≤ p) :
    Ready Z b r p := by
  have h : Z.cut.J = J := c.2.2.1
  rw [← h] at c bound
  exact ⟨⟨c.1,c.2.1.trans bound,c.2.2⟩,a.correct.series,len⟩

variable (h : Ready Z b r p) (A : Stage G)

def branchAt (g : G) :=
  scheme h.valid sz (cutBase base Z.cut.J) (all_keys h.split.2.2.1) pos (atRep A Z.cut.J g)

def fallback (g : G) : (atRep A Z.cut.J g).board.Answer :=
  answer h.valid sz (cutBase base Z.cut.J) (all_keys h.split.2.2.1) pos (atRep A Z.cut.J g)

def assembled : A.board.Answer :=
  merge sz base h.split A (fallback sz base pos h A)

def execute : Schreier.State G := (assembled sz base pos h A).val

theorem correct : (Schreier.reply (execute sz base pos h A)).Correct A.board.Match :=
  (assembled sz base pos h A).property

end QIso.VectorChain

