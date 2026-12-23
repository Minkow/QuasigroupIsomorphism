import Quasigroup.CarryEmbed
import Quasigroup.SweepBranches
import Quasigroup.CarryProduct

/-! The guard on the old subtable supplies the order and kernel estimates at every comparison within one proposed extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
open Sweep Short Schreier
variable {o : Sheet H K} {l : List Axis.{u}} {d : ℝ} {x y : α}

def Budget (l : List Axis.{u}) (b d : ℝ) (s : State (Perm α)) :=
  ∀ f L, s = some (f,L) → ∃ D : Cover (groupOf L) (space l).T,
    bits D.joint ≤ 5*d^2+d ∧ Cap (display l D).ker b

variable (c : Certified o l b) (a : Hit o) (room : volume l ≤ 2*d)
  (visible : H.level ≤ d)
include c room visible

theorem transfer {s : State (Perm α)} (h : Based a.group s) : Budget l b d s := by
  intro f L e
  obtain ⟨p,i⟩ := h f L e
  obtain ⟨D,w,_⟩ := c a
  refine ⟨D.pull p,(D.bits_pull p i).trans (joint_order a D visible room),?_⟩
  rw [display_ker]
  exact D.bounded p i w

variable (hx : x ∉ H.S) (hy : y ∉ K.S)

def proposed (o : Sheet H K) (hx : x ∉ H.S) (hy : y ∉ K.S) :=
  (Run.fromSheet o).attach hx hy

include a in
theorem layer (i : ℕ) :
    Budget l b d ((proposed o hx hy).build P Q Run.member Run.member_ok i).out :=
  transfer c a room visible
    (((Run.Good.original a.record).attach hx hy).build Run.member Run.member_ok P Q i).2

include a in
theorem result (u : P.gen (insert x (H.S : Set α)) = ↑H'.S) (K' : Stage Q)
    (ink : Ink α) :
    Budget l b d (Problem.trial o x u K' ink hx ⟨y,hy⟩) :=
  transfer c a room visible (((Run.Good.original a.record).attach hx hy).complete ink u K')

end QIso.Carry

