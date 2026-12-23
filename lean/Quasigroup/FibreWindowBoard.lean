import Quasigroup.FibreWindowHidden
import Quasigroup.FibreActionDisplay
import Quasigroup.FibreActionCache

/-! On the root stabilizer take orbits of the invisible translations on the auxiliary labels. Joining the result to the old base preserves the degree bound. The same construction covers an empty root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open FibreAction
variable [DecidableEq I] (R : Finset I) [Fintype I] [∀ i, Finite (E i)]
    (A : Board G) (B : Board H)

def restricted := B.pull (S.stabilizer R).subtype

def aux : Board (S.Over R) :=
  let X := restricted S R B
  let F := fill X (S.hidden R) (keys S R) (generate S R)
  { X := Classes X (S.hidden R)
    labels := F.labels
    index := F.index
    act := QuotientGroup.lift (S.hidden R) (down X (S.hidden R))
      (fun _ h => MonoidHom.mem_ker.mpr (killed _ _ h)) }

def board : Board (S.Over R) := A.join (aux S R B) (S.base R)

theorem degree : (board S R A B).degree ≤ A.degree + B.degree := by
  rw [board,Board.degree_join]
  exact Nat.add_le_add_left (FibreAction.size (restricted S R B) (S.hidden R)) _

theorem fixed (g : S.stabilizer R) (w : (aux S R B).act (S.proj R g) = 1)
    (y : B.X) : ∃ z, Gluing.read (ZMod p) E R z = 0 ∧ B.act (N.shift z) y = B.act g.val y := by
  let X := restricted S R B
  have h : down X (S.hidden R) g (name X (S.hidden R) y) = name X (S.hidden R) y :=
    Equiv.congr_fun w (name X (S.hidden R) y)
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := (FibreAction.fixes _ _ _ _).mp h
  exact ⟨_,hz,e⟩

end QIso.FibreWindow

