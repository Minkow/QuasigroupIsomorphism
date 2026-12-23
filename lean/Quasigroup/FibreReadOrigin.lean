import Quasigroup.FibreArchiveBasic
import Quasigroup.FibreEntryRow
import Quasigroup.FibreReadTrack

/-! At the initial call each independent coordinate acts on its own batch. These data are retained once and used at every later call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Fintype β] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active

structure Origin (D : Call V a b O) (Q : Table β) (w : Follow.Ink δ)
    (i : α → δ) (j : β → δ) (e : α ≃ β) (n k : ℕ) where
  W : PointAction (V := V) D.D
  perm : ∀ g, D.B.perm g = W.names.lists a (D.proj g)
  result : ∀ g J, D.B.ok g J ↔
    Test P Q (source w i) (target w j) ((W.perm g).trans e) (V.row J.val)
  inj : Function.Injective D.σ
  small : ∀ i, Nat.card (D.K i) ≤ n^k

variable [Finite O] (U : Base V O) (Q : Table β) (w : Follow.Ink δ)
    (i : α → δ) (j : β → δ) (e : α ≃ β)
    {l : ℕ} (s : BatchSeed.Cap V k) (lim : Fintype.card α ≤ 2^l) (f : Perm α)

def first (size : Fintype.card α ≤ n) :
    Origin (FibreEntry.entry U Q w i j e s lim f) Q w i j (f.trans e) n k where
  W := U.action (source w i)
  perm _ := rfl
  result _ _ := Iff.rfl
  inj := Function.injective_id
  small := U.order _ s size

end QIso.FibreRead

