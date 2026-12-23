import Quasigroup.KnownBoardFunded

/-! At every interim group take the pullback of the same auxiliary register. The empty record uses a separate trivial cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep Geometry Follow Finset
variable [Fintype α] {P Q : Table α} {H H' : Stage P} {K : Stage Q}
    {o : Sheet H K} {s : State (Perm α)}

def Allocation (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) (s : State (Perm α)) :=
  ∀ f L, s = some (f,L) → Funded (groupOf L) l n c ε

variable (law : Laws.{u} c) (w : Window n c ε)
    (cert : Certified o l (((tableZ n ε ^ 6:ℕ):ℝ)*Real.logb 2 n))
    (room : Carry.volume l ≤ 2*Real.logb 2 n) (visible : H.level ≤ Real.logb 2 n)

include law cert room visible

theorem available (a : Hit o) : Funded a.group l n c ε := by
  obtain ⟨D,cap,enc⟩ := cert a
  refine ⟨D,joint_order a D visible room,?_,enc⟩
  rw [allowance_eq]
  exact Carry.mass a law.permutation.price (PrimeBridge.linear law.classicalGroups.primitive)
    law.outer law.permutation D cap visible (by positivity)

include w
theorem dispatch
    (pay : ∀ (J : Type u) [Group J], (Run.fromSheet o).Good J → Based J s) :
    Allocation l n c ε s := by
  intro r L e
  cases h : o.data.out with
  | none =>
    have m : Based PUnit.{u+1} s := by
      apply pay
      apply Run.Good.load_of
      · rw [h]
        exact Based.empty _
      intro f g z
      rw [h] at z
      exact z.elim
    obtain ⟨π,i⟩ := m r L e
    exact (Funded.minimal w).restrict π i
  | some v =>
    obtain ⟨f,M⟩ := v
    obtain ⟨π,i⟩ := pay _ (Run.Good.original h) r L e
    exact (available law cert room visible ⟨f,M,h⟩).restrict π i

theorem inspect (K' : Stage Q) (a : Ink α) : ∀ z ∈ (Problem.inspect o K' a).log,
    Allocation l n c ε z.input :=
  fun z e => dispatch law w cert room visible (fun _ _ u => Problem.inspect_groups o K' a u z e)

theorem billed (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
    (K' : Stage Q) (a : Ink α) :
    ∀ z ∈ (Problem.bill o x u K' a).log, Allocation l n c ε z.input :=
  fun z e => dispatch law w cert room visible (fun _ _ t => Problem.bill_groups o x u K' a t z e)

end QIso.KnownBoard

