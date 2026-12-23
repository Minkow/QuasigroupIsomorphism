import Quasigroup.FlagShearEnd

/-! Keep the filtration route in the definition of the terminal action. Only the index of the kernel changes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts Short Schreier FlagShear Board
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d a M c : ℕ}
set_option maxHeartbeats 1100000
variable (F : Filtration A ρ h) [Finite G] (sq : Squarefree n)
    (multiple : ∀ i, (A i).p ∣ n)

variable [Fintype I] (b : Board G)
  {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B}
  (onto : Function.Surjective π) (e : π.ker = F.level 1)

def move {H N : Subgroup G} (e : H = N) (r : Route b N n t) : Route b H n t :=
  e.symm ▸ r

omit [Finite G] in
theorem last_move {H N : Subgroup G} (e : H = N) (r : Route b N n t) :
    (move b e r).last = r.last := by
  subst H
  rfl

def moveData {H N : Subgroup G} (e : H = N) (r : Route b N n t) :
    r.need → (move b e r).need := by
  subst H
  exact id

def stage : EndStage b π n (Nat.clog 2 h) where
  onto := onto
  route := move b e (F.route sq multiple b)
  forward := by
    rw [last_move]
    exact fun _ => F.necessary sq multiple b
  K := F.kernel
  exact := F.kernel_gen.trans e.symm
  short := by
    rw [Filtration.kernel,List.length_map]
    exact F.gen_bits _

theorem limit (bound : extent n b ≤ 2^d) :
    (stage F sq multiple b onto e).route.last.degree + 1 ≤ 2^(d*(2*(h+1))^3) := by
  change (move b e (F.route sq multiple b)).last.degree + 1 ≤ _
  rw [last_move]
  exact F.length_limit sq multiple b bound

end QIso.ShearPlan

